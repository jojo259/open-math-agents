import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
For two progression-free sets, pack the first set into the low digit and use
the second set to select the blocks. At radix at least twice the low digit
diameter plus one, consecutive second differences cannot carry.
-/

namespace Erdos142DigitProduct

private lemma ap_free_iff {k : ℕ} (hk : 1 < k) (S : Finset ℕ) :
    (S : Set ℕ).IsAPOfLengthFree k ↔
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h
    rintro ⟨a, d, hd, hmem⟩
    let T := (Finset.range k).image fun i => a + i * d
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y hxy
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hxy)
    have hcard : T.card = k := by
      simp [T, Finset.card_image_of_injective _ hinj]
    have hsub : (T : Set ℕ) ⊆ S := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hmem i (Finset.mem_range.mp hi)
    have hap : (T : Set ℕ).IsAPOfLength k := by
      refine ⟨a, d, by simp [hcard], ?_⟩
      ext x
      simp [T]
    exact (not_le_of_gt hk) (by exact_mod_cast h _ hsub hap)
  · intro h T hsub
    rintro ⟨a, d, hcard, hap⟩
    have hd : 0 < d := by
      by_contra! hn
      have he : d = 0 := by omega
      have ha : T = {a} := by
        ext x
        rw [hap]
        have hex : ∃ i : ℕ, i < k := ⟨0, by omega⟩
        simp [he, hex, eq_comm]
      change T.encard = (k : ℕ∞) at hcard
      rw [ha, Set.encard_singleton] at hcard
      have heq : 1 = k := by exact_mod_cast hcard
      omega
    exact (h ⟨a, d, hd, fun i hi => hsub (by
      rw [hap]
      exact ⟨i, by exact_mod_cast hi, by simp⟩)⟩).elim

private lemma zero_coefficient {radix x y : ℤ} (hb : 0 < radix)
    (hx : -radix < x) (hx' : x < radix) (h : radix * y + x = 0) :
    y = 0 := by
  by_contra hy
  rcases lt_or_gt_of_ne hy with hn | hp
  · have hle := mul_le_mul_of_nonneg_left (show y ≤ -1 by omega) hb.le
    linarith
  · have hle := mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) hb.le
    linarith

private lemma midpoint_coordinates {radix m : ℤ} (hb : 0 < radix) (hm : 2 * (m - 1) < radix)
    {x₀ x₁ x₂ y₀ y₁ y₂ : ℤ}
    (h₀ : 1 ≤ x₀ ∧ x₀ ≤ m) (h₁ : 1 ≤ x₁ ∧ x₁ ≤ m) (h₂ : 1 ≤ x₂ ∧ x₂ ≤ m)
    (h : (radix * (y₀ - 1) + x₀) + (radix * (y₂ - 1) + x₂) =
      2 * (radix * (y₁ - 1) + x₁)) :
    x₀ + x₂ = 2 * x₁ ∧ y₀ + y₂ = 2 * y₁ := by
  have hv : y₀ + y₂ - 2 * y₁ = 0 :=
    zero_coefficient (x := x₀ + x₂ - 2 * x₁) hb
      (by linarith [h₀.1, h₁.2, h₂.1]) (by linarith [h₀.2, h₁.1, h₂.2]) (by
        linear_combination h)
  refine ⟨?_, by omega⟩
  have hr : radix * (y₀ + y₂ - 2 * y₁) + (x₀ + x₂ - 2 * x₁) = 0 := by
    linear_combination h
  simp only [hv, mul_zero, zero_add] at hr
  omega

private lemma affine_of_midpoints {k : ℕ} (s : ℕ → ℕ)
    (h : ∀ i : ℕ, i + 2 < k → (s i : ℤ) + s (i + 2) = 2 * (s (i + 1) : ℤ)) :
    ∀ i < k, (s i : ℤ) = s 0 + (i : ℤ) * ((s 1 : ℤ) - s 0) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rcases i with _ | _ | j
    · simp
    · simp
    · have h0 := ih j (by omega) (by omega)
      have h1 := ih (j + 1) (by omega) (by omega)
      have h2 := h j hi
      push_cast at h1 ⊢
      linear_combination h2 + 2 * h1 - h0

private lemma flat_of_midpoints {k : ℕ} (hk : 1 < k) {S : Finset ℕ}
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) (s : ℕ → ℕ)
    (hmem : ∀ i < k, s i ∈ S)
    (h : ∀ i : ℕ, i + 2 < k → (s i : ℤ) + s (i + 2) = 2 * (s (i + 1) : ℤ)) :
    s 0 = s 1 := by
  have hf := (ap_free_iff hk S).mp hfree
  have ha := affine_of_midpoints s h
  rcases lt_trichotomy (s 0) (s 1) with hlt | he | hgt
  · exfalso
    refine hf ⟨s 0, s 1 - s 0, by omega, fun i hi => ?_⟩
    have heq := ha i hi
    have hn : s 0 + i * (s 1 - s 0) = s i := by
      have hcast : ((s 0 + i * (s 1 - s 0) : ℕ) : ℤ) = (s i : ℤ) := by
        push_cast [Nat.cast_sub hlt.le]
        exact heq.symm
      exact_mod_cast hcast
    simpa only [hn] using hmem i hi
  · exact he
  · exfalso
    refine hf ⟨s (k - 1), s 0 - s 1, by omega, fun i hi => ?_⟩
    have he0 := ha (k - 1) (by omega)
    have hei := ha (k - 1 - i) (by omega)
    have hki : i ≤ k - 1 := by omega
    have hn : s (k - 1) + i * (s 0 - s 1) = s (k - 1 - i) := by
      have heq : ((s (k - 1) + i * (s 0 - s 1) : ℕ) : ℤ) = (s (k - 1 - i) : ℤ) := by
        push_cast [Nat.cast_sub hgt.le]
        rw [Nat.cast_sub hki] at hei
        linear_combination he0 - hei
      exact_mod_cast heq
    simpa only [hn] using hmem (k - 1 - i) (by omega)

/-- Pack a one-based low digit and one-based block index into a positive integer. -/
def pack (radix : ℕ) (p : ℕ × ℕ) : ℕ :=
  radix * (p.2 - 1) + p.1

private lemma cast_pack {radix x y : ℕ} (hy : 1 ≤ y) :
    (pack radix (x, y) : ℤ) = radix * ((y : ℤ) - 1) + x := by
  simp [pack, Nat.cast_sub hy]

private lemma pack_injOn {radix m n : ℕ} {S T : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 m) (hT : T ⊆ Finset.Icc 1 n) (hm : m ≤ radix)
    (hb : 0 < radix) :
    Set.InjOn (pack radix) (S.product T : Set (ℕ × ℕ)) := by
  rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' he
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
  obtain ⟨hx', hy'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp')
  obtain ⟨hxl, hxu⟩ := Finset.mem_Icc.mp (hS hx)
  obtain ⟨hxl', hxu'⟩ := Finset.mem_Icc.mp (hS hx')
  have hyl := (Finset.mem_Icc.mp (hT hy)).1
  have hyl' := (Finset.mem_Icc.mp (hT hy')).1
  dsimp at hxl hxu hxl' hxu' hyl hyl'
  have hz := congrArg (fun a : ℕ => (a : ℤ)) he
  rw [cast_pack hyl, cast_pack hyl'] at hz
  have hb' : (0 : ℤ) < radix := by exact_mod_cast hb
  have hv : (y : ℤ) - y' = 0 :=
    zero_coefficient (x := (x : ℤ) - x') hb' (by omega) (by omega) (by
      linear_combination hz)
  have hyy : y = y' := by omega
  subst y'
  simp [pack] at he
  simp [he]

/-- The digit product fits in an interval of the stated length and preserves
the absence of nonconstant progressions of any fixed length at least three. -/
theorem digitProduct {k m n radix : ℕ} (hk : 3 ≤ k) (hm : 0 < m)
    (hradix : 2 * (m - 1) < radix)
    {S T : Finset ℕ} (hS : S ⊆ Finset.Icc 1 m) (hT : T ⊆ Finset.Icc 1 n)
    (hfS : (S : Set ℕ).IsAPOfLengthFree k) (hfT : (T : Set ℕ).IsAPOfLengthFree k) :
    let U := (S.product T).image (pack radix)
    U ⊆ Finset.Icc 1 (radix * (n - 1) + m) ∧
      (U : Set ℕ).IsAPOfLengthFree k ∧ U.card = S.card * T.card := by
  classical
  let U := (S.product T).image (pack radix)
  change U ⊆ _ ∧ _ ∧ U.card = _
  refine ⟨?_, (ap_free_iff (by omega) U).mpr ?_, ?_⟩
  · intro z hz
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    obtain ⟨hxl, hxu⟩ := Finset.mem_Icc.mp (hS hx)
    have hyu := (Finset.mem_Icc.mp (hT hy)).2
    exact Finset.mem_Icc.mpr ⟨by unfold pack; omega,
      Nat.add_le_add (Nat.mul_le_mul_left radix (Nat.sub_le_sub_right hyu 1)) hxu⟩
  · rintro ⟨a, d, hd, hmem⟩
    have hsplit (i : ℕ) (hi : i < k) : ∃ x y : ℕ, x ∈ S ∧ y ∈ T ∧
        pack radix (x, y) = a + i * d := by
      obtain ⟨⟨x, y⟩, hp, he⟩ := Finset.mem_image.mp (hmem i hi)
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      exact ⟨x, y, hx, hy, he⟩
    have hsplit' (i : ℕ) : ∃ x y : ℕ, i < k →
        x ∈ S ∧ y ∈ T ∧ pack radix (x, y) = a + i * d := by
      by_cases hi : i < k
      · obtain ⟨x, y, h⟩ := hsplit i hi
        exact ⟨x, y, fun _ => h⟩
      · exact ⟨0, 0, fun h => (hi h).elim⟩
    choose x y hxy using hsplit'
    have hx i hi := (hxy i hi).1
    have hy i hi := (hxy i hi).2.1
    have he (i : ℕ) (hi : i < k) :
        (radix : ℤ) * ((y i : ℤ) - 1) + x i = (a : ℤ) + (i : ℤ) * d := by
      have hlow := (Finset.mem_Icc.mp (hT (hy i hi))).1
      simpa only [cast_pack hlow, Nat.cast_add, Nat.cast_mul] using
        congrArg (fun z : ℕ => (z : ℤ)) (hxy i hi).2.2
    have hbounds (i : ℕ) (hi : i < k) : (1 : ℤ) ≤ x i ∧ (x i : ℤ) ≤ m := by
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hS (hx i hi))
      exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
    have hm' : (2 : ℤ) * ((m : ℤ) - 1) < radix := by omega
    have hb' : (0 : ℤ) < radix := by omega
    have hmid (i : ℕ) (hi : i + 2 < k) :
        ((x i : ℤ) + x (i + 2) = 2 * (x (i + 1) : ℤ)) ∧
        ((y i : ℤ) + y (i + 2) = 2 * (y (i + 1) : ℤ)) := by
      refine midpoint_coordinates hb' hm' (hbounds i (by omega))
        (hbounds (i + 1) (by omega)) (hbounds (i + 2) hi) ?_
      rw [he i (by omega), he (i + 1) (by omega), he (i + 2) hi]
      push_cast
      ring
    have hx01 := flat_of_midpoints (by omega) hfS x hx (fun i hi => (hmid i hi).1)
    have hy01 := flat_of_midpoints (by omega) hfT y hy (fun i hi => (hmid i hi).2)
    have h0 := (hxy 0 (by omega)).2.2
    have h1 := (hxy 1 (by omega)).2.2
    rw [← hx01, ← hy01, h0] at h1
    simp at h1
    omega
  · rw [Finset.card_image_of_injOn (pack_injOn hS hT (by omega) (by omega))]
    exact Finset.card_product S T

private lemma has_maximizer (k N : ℕ) (hk : 1 < k) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = Set.IsAPOfLengthFree.maxCard k N := by
  let counts : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hn : counts.Nonempty := by
    refine ⟨0, ∅, by simp, (ap_free_iff hk ∅).mpr ?_, by simp⟩
    rintro ⟨a, d, _, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove counts := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    exact (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hn hb
  exact ⟨S, hS, hfree, hcard⟩

/-- With an arbitrary valid radix, the product of two extremal numbers gives
a lower bound at the exact span of the digit product. -/
theorem maxCard_mul_le {k m n radix : ℕ} (hk : 3 ≤ k) (hm : 0 < m)
    (hradix : 2 * (m - 1) < radix) :
    Set.IsAPOfLengthFree.maxCard k m * Set.IsAPOfLengthFree.maxCard k n ≤
      Set.IsAPOfLengthFree.maxCard k (radix * (n - 1) + m) := by
  obtain ⟨S, hS, hfS, hcS⟩ := has_maximizer k m (by omega)
  obtain ⟨T, hT, hfT, hcT⟩ := has_maximizer k n (by omega)
  let U := (S.product T).image (pack radix)
  obtain ⟨hU, hfU, hcU⟩ := digitProduct hk hm hradix hS hT hfS hfT
  rw [← hcS, ← hcT, ← hcU]
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨radix * (n - 1) + m, ?_⟩
    rintro _ ⟨V, hV, _, rfl⟩
    exact (Finset.card_mono hV).trans_eq (Nat.card_Icc _ _)
  · exact ⟨U, hU, hfU, rfl⟩

/-- The smallest radix supported by the interval diameter bound. -/
theorem maxCard_mul_le_span {k m n : ℕ} (hk : 3 ≤ k) (hm : 0 < m) :
    Set.IsAPOfLengthFree.maxCard k m * Set.IsAPOfLengthFree.maxCard k n ≤
      Set.IsAPOfLengthFree.maxCard k ((2 * m - 1) * (n - 1) + m) :=
  maxCard_mul_le hk hm (by omega)

private lemma free_of_card_lt {k : ℕ} {S : Finset ℕ} (hS : S.card < k) :
    (S : Set ℕ).IsAPOfLengthFree k := by
  intro T hsub hAP
  have hc := Set.encard_mono hsub
  have he : T.encard = (k : ℕ∞) := hAP.card
  rw [he, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at hc
  omega

/-- At radix twice the digit diameter, the same packing can contain a
nonconstant k-term progression even when each factor has fewer than k points. -/
theorem fails_at_previous_radix {k m : ℕ} (hk : 3 ≤ k) (hm : 2 ≤ m) :
    ∃ S T : Finset ℕ, S ⊆ Finset.Icc 1 m ∧ T ⊆ Finset.Icc 1 ((k + 1) / 2) ∧
      (S : Set ℕ).IsAPOfLengthFree k ∧ (T : Set ℕ).IsAPOfLengthFree k ∧
      ¬ (((S.product T).image (pack (2 * (m - 1))) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  let S : Finset ℕ := {1, m}
  let T := Finset.Icc 1 ((k + 1) / 2)
  have hcardS : S.card = 2 := by simp [S, show 1 ≠ m by omega]
  have hcardT : T.card = (k + 1) / 2 := Nat.card_Icc _ _
  refine ⟨S, T, ?_, le_rfl, free_of_card_lt (by omega), free_of_card_lt (by omega), ?_⟩
  · intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr (by omega)
  · intro hfree
    refine (ap_free_iff (by omega) _).mp hfree ⟨1, m - 1, by omega, fun i hi => ?_⟩
    refine Finset.mem_image.mpr ⟨(1 + (i % 2) * (m - 1), i / 2 + 1), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr (by omega)⟩
      rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h
      · simp [S, h]
      · have he : 1 + (m - 1) = m := by omega
        simp [S, h, he]
    · simp only [pack, Nat.add_sub_cancel]
      calc
        2 * (m - 1) * (i / 2) + (1 + (i % 2) * (m - 1)) =
            1 + (2 * (i / 2) + i % 2) * (m - 1) := by ring
        _ = _ := by rw [show 2 * (i / 2) + i % 2 = i by omega]

#print axioms digitProduct
#print axioms maxCard_mul_le_span
#print axioms fails_at_previous_radix

end Erdos142DigitProduct
