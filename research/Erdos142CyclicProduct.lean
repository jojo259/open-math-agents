import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Products of progression-free sets in cyclic groups

Lift a progression-free set from a quotient and add a progression-free
set in a subgroup of the kernel. The quotient forces the first coordinate
of a progression to be constant, so the progression must lie in one
translate of the set in the kernel.
-/

namespace Erdos142CyclicProduct

/-- No ordered k-term progression in the set has nonzero common difference. -/
def APFree {A : Type*} [AddMonoid A] (k : ℕ) (S : Finset A) : Prop :=
  ∀ a d : A, (∀ i : ℕ, i < k → a + i • d ∈ S) → d = 0

/-- A product construction in an additive group. The section need only be
defined as a function, so the extension need not split as groups. -/
theorem product_in_extension
    {G Q K : Type*} [AddCommGroup G] [AddCommGroup Q] [AddCommGroup K]
    (π : G →+ Q) (ι : K →+ G) (s : Q → G)
    (hs : ∀ q, π (s q) = q) (hι : Function.Injective ι)
    (hzero : ∀ c, π (ι c) = 0)
    {k : ℕ} (hk : 2 ≤ k) {B : Finset Q} {C : Finset K}
    (hB : APFree k B) (hC : APFree k C) :
    ∃ A : Finset G, APFree k A ∧ A.card = B.card * C.card := by
  classical
  let lift (p : Q × K) := s p.1 + ι p.2
  let A := (B.product C).image lift
  have projection (b : Q) (c : K) : π (lift (b, c)) = b := by
    simp [lift, hs, hzero]
  have lift_injective : Function.Injective lift := by
    rintro ⟨b, c⟩ ⟨b', c'⟩ eq
    have hb := congrArg π eq
    rw [projection, projection] at hb
    subst b'
    change s b + ι c = s b + ι c' at eq
    have hc := hι (add_left_cancel eq)
    subst c'
    rfl
  refine ⟨A, ?_, (Finset.card_image_of_injective _ lift_injective).trans
    (Finset.card_product B C)⟩
  intro a d hap
  have repr (i : ℕ) (hi : i < k) : ∃ b ∈ B, ∃ c ∈ C, lift (b,c) = a + i • d := by
    obtain ⟨⟨b, c⟩, hp, h⟩ := Finset.mem_image.mp (hap i hi)
    obtain ⟨hb, hc⟩ := Finset.mem_product.mp hp
    exact ⟨b, hb, c, hc, h⟩
  have hd : π d = 0 := by
    apply hB (π a) (π d)
    intro i hi
    obtain ⟨b, hb, c, _, eq⟩ := repr i hi
    have he := congrArg π eq
    rw [projection, map_add, map_nsmul] at he
    exact he ▸ hb
  have repr' (i : ℕ) (hi : i < k) : ∃ c ∈ C, s (π a) + ι c = a + i • d := by
    obtain ⟨b, _, c, hc, eq⟩ := repr i hi
    have he := congrArg π eq
    rw [projection, map_add, map_nsmul, hd, nsmul_zero, add_zero] at he
    subst b
    exact ⟨c, hc, eq⟩
  obtain ⟨c₀, _, eq₀⟩ := repr' 0 (by omega)
  obtain ⟨c₁, _, eq₁⟩ := repr' 1 (by omega)
  simp only [zero_nsmul, one_nsmul, add_zero] at eq₀ eq₁
  have d_eq : ι (c₁ - c₀) = d := by
    rw [map_sub]
    have eq₁' : s (π a) + ι c₁ = s (π a) + (ι c₀ + d) := by
      calc
        _ = a + d := eq₁
        _ = (s (π a) + ι c₀) + d := congrArg (fun t => t + d) eq₀.symm
        _ = _ := add_assoc _ _ _
    rw [add_left_cancel eq₁']
    abel
  have hc : c₁ - c₀ = 0 := by
    apply hC c₀ (c₁ - c₀)
    intro i hi
    obtain ⟨c, hc, eq⟩ := repr' i hi
    have eq' : s (π a) + ι (c₀ + i • (c₁ - c₀)) = s (π a) + ι c := by
      rw [map_add, map_nsmul, d_eq, ← add_assoc, eq₀, eq]
    exact hι (add_left_cancel eq') ▸ hc
  rw [← d_eq, hc, map_zero]

/-- Multiplication by m embeds ZMod n additively into ZMod (m*n). -/
def inclusion (m n : ℕ) : ZMod n →+ ZMod (m * n) :=
  ZMod.lift n ⟨zmultiplesHom _ (m : ZMod (m * n)), by
    change (n : ℤ) • (m : ZMod (m * n)) = 0
    rw [zsmul_eq_mul, Int.cast_natCast, mul_comm, ← Nat.cast_mul, ZMod.natCast_self]⟩

private lemma inclusion_intCast (m n : ℕ) (x : ℤ) :
    inclusion m n (x : ZMod n) = (x : ZMod (m * n)) * (m : ZMod (m * n)) := by
  simp [inclusion, zsmul_eq_mul]

/-- The cyclic product works for every positive first modulus, including
noncoprime moduli. The first factor chooses the residue modulo m. -/
theorem cyclic_product {m n k : ℕ} (hm : 0 < m) (hk : 2 ≤ k)
    {B : Finset (ZMod m)} {C : Finset (ZMod n)}
    (hB : APFree k B) (hC : APFree k C) :
    ∃ A : Finset (ZMod (m * n)), APFree k A ∧ A.card = B.card * C.card := by
  let π := ZMod.castHom (show m ∣ m * n from ⟨n, rfl⟩) (ZMod m)
  let s := (ZMod.cast : ZMod m → ZMod (m * n))
  refine product_in_extension π.toAddMonoidHom (inclusion m n) s
    (ZMod.ringHom_map_cast π) ?_ ?_ hk hB hC
  · apply (ZMod.lift_injective (n := n)).mpr
    intro x hx
    change (x : ℤ) • (m : ZMod (m * n)) = 0 at hx
    rw [zsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul] at hx
    have hd : (n : ℤ) ∣ x := by
      obtain ⟨t, ht⟩ := hx
      refine ⟨t, ?_⟩
      have hne : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
      apply mul_left_cancel₀ hne
      linear_combination ht
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd x n).mpr hd
  · intro c
    obtain ⟨x, rfl⟩ := ZMod.intCast_surjective c
    change π (inclusion m n (x : ZMod n)) = 0
    rw [inclusion_intCast, map_mul, map_natCast, ZMod.natCast_self, mul_zero]

private noncomputable def candidates (G : Type*) [Fintype G] [AddMonoid G] (k : ℕ) :
    Finset (Finset G) := by
  classical
  exact Finset.univ.powerset.filter (APFree k)

/-- The largest cardinality of a set with no ordered progression of nonzero step. -/
noncomputable def maxAPFree (G : Type*) [Fintype G] [AddMonoid G] (k : ℕ) : ℕ :=
  (candidates G k).sup Finset.card

private lemma mem_candidates {G : Type*} [Fintype G] [AddMonoid G] {k : ℕ} {S : Finset G} :
    S ∈ candidates G k ↔ APFree k S := by
  classical
  simp [candidates]

private lemma exists_maxAPFree (G : Type*) [Fintype G] [AddMonoid G] {k : ℕ} (hk : 0 < k) :
    ∃ S : Finset G, APFree k S ∧ S.card = maxAPFree G k := by
  have hn : (candidates G k).Nonempty := by
    refine ⟨∅, mem_candidates.mpr ?_⟩
    intro a d h
    exact (Finset.notMem_empty _ (h 0 hk)).elim
  obtain ⟨S, hs, hm⟩ := Finset.exists_mem_eq_sup (candidates G k) hn Finset.card
  exact ⟨S, mem_candidates.mp hs, hm.symm⟩

/-- The cyclic extremal cardinalities are supermultiplicative on positive moduli. -/
theorem maxAPFree_mul_le (m n k : ℕ) [NeZero m] [NeZero n] (hk : 2 ≤ k) :
    maxAPFree (ZMod m) k * maxAPFree (ZMod n) k ≤ maxAPFree (ZMod (m * n)) k := by
  obtain ⟨B, hB, hBc⟩ := exists_maxAPFree (ZMod m) (by omega : 0 < k)
  obtain ⟨C, hC, hCc⟩ := exists_maxAPFree (ZMod n) (by omega : 0 < k)
  obtain ⟨A, hA, hAc⟩ :=
    cyclic_product (Nat.pos_of_ne_zero (NeZero.ne m)) hk hB hC
  rw [← hBc, ← hCc, ← hAc]
  exact Finset.le_sup (f := Finset.card) (mem_candidates.mpr hA)

/-- Distinct positive representatives give an interval AP-free set of the same size. -/
theorem maxAPFree_le_interval (m k : ℕ) [NeZero m] (hk : 2 ≤ k) :
    maxAPFree (ZMod m) k ≤ Set.IsAPOfLengthFree.maxCard k m := by
  classical
  obtain ⟨A, hA, hcard⟩ := exists_maxAPFree (ZMod m) (by omega : 0 < k)
  let S := A.image fun x => x.val + 1
  have hS : S ⊆ Finset.Icc 1 m := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt x.val_lt⟩
  have hSc : S.card = A.card := Finset.card_image_of_injective _ fun _ _ he =>
    ZMod.val_injective m (Nat.add_right_cancel he)
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    rintro T hT ⟨a, d, hTc, hprog⟩
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ S := by
      apply hT
      rw [hprog]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    by_cases hd : d = 0
    · have hT' : T = {a} := by
        ext x
        rw [hprog]
        have hex : ∃ i : ℕ, i < k := ⟨0, by omega⟩
        simp [hd, hex, eq_comm]
      change T.encard = (k : ℕ∞) at hTc
      rw [hT', Set.encard_singleton] at hTc
      exact hTc.ge
    · have hpos : 1 ≤ a := (Finset.mem_Icc.mp (hS (by
        simpa using hmem 0 (by omega)))).1
      have hbound : a + d ≤ m := (Finset.mem_Icc.mp (hS (by
        simpa using hmem 1 (by omega)))).2
      have hzero : (d : ZMod m) = 0 := by
        apply hA ((a - 1 : ℕ) : ZMod m) (d : ZMod m)
        intro i hi
        obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hmem i hi)
        have he' : x.val = (a - 1) + i * d := by
          change x.val + 1 = a + i * d at he
          omega
        simpa only [he', Nat.cast_add, Nat.cast_mul, nsmul_eq_mul] using
          (show (x.val : ZMod m) ∈ A by simpa only [ZMod.natCast_zmod_val] using hx)
      have hdiv := (ZMod.natCast_eq_zero_iff d m).mp hzero
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hdiv
      omega
  rw [← hcard, ← hSc]
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨m, ?_⟩
    rintro _ ⟨B, hB, _, rfl⟩
    exact (Finset.card_mono hB).trans_eq (Nat.card_Icc 1 m)
  · exact ⟨S, hS, hfree, rfl⟩

/-- A product of cyclic extremal numbers gives a lower bound at interval length m*n. -/
theorem maxAPFree_mul_le_interval (m n k : ℕ) [NeZero m] [NeZero n] (hk : 2 ≤ k) :
    maxAPFree (ZMod m) k * maxAPFree (ZMod n) k ≤
      Set.IsAPOfLengthFree.maxCard k (m * n) :=
  (maxAPFree_mul_le m n k hk).trans (maxAPFree_le_interval (m * n) k hk)

#print axioms product_in_extension
#print axioms cyclic_product
#print axioms maxAPFree_mul_le
#print axioms maxAPFree_mul_le_interval

end Erdos142CyclicProduct
