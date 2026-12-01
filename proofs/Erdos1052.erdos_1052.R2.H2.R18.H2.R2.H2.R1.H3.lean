import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2_H2_R1
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Proof of `Erdos1052.erdos_1052.R2.H2.R18.H2.R2.H2.R1.H3`:
finiteness of powers of two in bounded-length unit-fraction products equal to a fixed rational. -/

open Finset

private lemma prod_pos_of_pos (T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p) :
    (0 : ℚ) < ∏ p ∈ T, (1 + (p : ℚ)⁻¹) := by
  apply Finset.prod_pos
  intro p hp
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hT p hp
  positivity

private lemma exists_gap : ∀ (K : ℕ) (r : ℚ), 0 < r →
    ∃ δ : ℚ, 0 < δ ∧ ∀ T : Finset ℕ, T.card ≤ K → (∀ p ∈ T, 0 < p) →
      (∏ p ∈ T, (1 + (p : ℚ)⁻¹)) < r → (∏ p ∈ T, (1 + (p : ℚ)⁻¹)) ≤ r - δ
  | 0, r, hr => by
    by_cases h1 : (1 : ℚ) < r
    · refine ⟨r - 1, by linarith, fun T hcard _ _ => ?_⟩
      have hT : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      subst hT
      simp
    · refine ⟨1, by norm_num, fun T hcard _ hlt => ?_⟩
      have hT : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      subst hT
      simp at hlt
      linarith
  | K + 1, r, hr => by
    classical
    obtain ⟨δ₀, hδ₀, h0⟩ := exists_gap K r hr
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * r / δ₀)
    let M : ℕ := max M₀ 1
    have hM_ge1 : 1 ≤ M := le_max_right _ _
    have hM_gt : 2 * r / δ₀ < (M : ℚ) := lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_left M₀ 1)
    have hbranch : ∀ m : ℕ, 1 ≤ m →
        ∃ δ : ℚ, 0 < δ ∧ ∀ T' : Finset ℕ, T'.card ≤ K → (∀ p ∈ T', 0 < p) →
          (∏ p ∈ T', (1 + (p : ℚ)⁻¹)) < r * (m : ℚ) / ((m : ℚ) + 1) →
          (∏ p ∈ T', (1 + (p : ℚ)⁻¹)) ≤ r * (m : ℚ) / ((m : ℚ) + 1) - δ := by
      intro m hm
      have hmq : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
      exact exists_gap K (r * (m : ℚ) / ((m : ℚ) + 1)) (by positivity)
    let δfn (m : ℕ) : ℚ :=
      if h : 1 ≤ m then (hbranch m h).choose else 1
    have hδfn_pos (m : ℕ) : 0 < δfn m := by
      dsimp only [δfn]
      split_ifs with h
      · exact (hbranch m h).choose_spec.1
      · norm_num
    let S : Finset ℚ := insert (δ₀ / 2) ((Finset.Ico 1 M).image δfn)
    have hSne : S.Nonempty := ⟨δ₀ / 2, Finset.mem_insert_self _ _⟩
    let δ : ℚ := S.min' hSne
    have hδ_pos : 0 < δ := by
      have hmem : δ ∈ S := Finset.min'_mem S hSne
      rcases Finset.mem_insert.mp hmem with h | h
      · rw [h]; linarith
      · obtain ⟨m, _, hm_eq⟩ := Finset.mem_image.mp h
        rw [← hm_eq]
        exact hδfn_pos m
    have hδ_le0 : δ ≤ δ₀ / 2 := Finset.min'_le S _ (Finset.mem_insert_self _ _)
    have hδ_lem : ∀ m ∈ Finset.Ico 1 M, δ ≤ δfn m := fun m hm =>
      Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δfn hm))
    refine ⟨δ, hδ_pos, ?_⟩
    intro T hcard hTpos hPlt
    by_cases hsmall : T.card ≤ K
    · have := h0 T hsmall hTpos hPlt
      linarith
    · have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      let m := T.min' hTne
      have hmT : m ∈ T := Finset.min'_mem T hTne
      have hm_pos : 0 < m := hTpos m hmT
      have hmq : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
      let T' := T.erase m
      have hT'card : T'.card ≤ K := by
        dsimp only [T']
        rw [Finset.card_erase_of_mem hmT]
        omega
      have hT'pos : ∀ p ∈ T', 0 < p := fun p hp => hTpos p (Finset.mem_of_mem_erase hp)
      have hPsplit : (∏ p ∈ T, (1 + (p : ℚ)⁻¹)) =
          (1 + (m : ℚ)⁻¹) * (∏ p ∈ T', (1 + (p : ℚ)⁻¹)) := by
        rw [← Finset.mul_prod_erase T _ hmT]
      have hP'pos : 0 < ∏ p ∈ T', (1 + (p : ℚ)⁻¹) := prod_pos_of_pos T' hT'pos
      have hm_factor_gt : (1 : ℚ) < 1 + (m : ℚ)⁻¹ := by
        have : (0 : ℚ) < (m : ℚ)⁻¹ := inv_pos.mpr hmq
        linarith
      by_cases hmM : M ≤ m
      · have hP'lt : (∏ p ∈ T', (1 + (p : ℚ)⁻¹)) < r := by
          have : (∏ p ∈ T', (1 + (p : ℚ)⁻¹)) < (1 + (m : ℚ)⁻¹) * (∏ p ∈ T', (1 + (p : ℚ)⁻¹)) :=
            lt_mul_of_one_lt_left hP'pos hm_factor_gt
          linarith
        have hP'le : (∏ p ∈ T', (1 + (p : ℚ)⁻¹)) ≤ r - δ₀ := h0 T' hT'card hT'pos hP'lt
        have hrm : r * (m : ℚ)⁻¹ ≤ δ₀ / 2 := by
          have hMm : (M : ℚ) ≤ (m : ℚ) := by exact_mod_cast hmM
          have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM_ge1
          have h1 : 2 * r < (M : ℚ) * δ₀ := (div_lt_iff₀ hδ₀).mp hM_gt
          have h2 : 2 * r ≤ (m : ℚ) * δ₀ := by nlinarith
          rw [← div_eq_mul_inv, div_le_iff₀ hmq]
          linarith
        have h1 : (1 + (m : ℚ)⁻¹) * (∏ p ∈ T', (1 + (p : ℚ)⁻¹)) ≤ (1 + (m : ℚ)⁻¹) * (r - δ₀) :=
          mul_le_mul_of_nonneg_left hP'le (by positivity)
        have h2 : (r - δ₀) * (m : ℚ)⁻¹ ≤ r * (m : ℚ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        rw [hPsplit]
        linarith
      · have hm_mem : m ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨hm_pos, by omega⟩
        have hfac_eq : (1 + (m : ℚ)⁻¹) = ((m : ℚ) + 1) / (m : ℚ) := by
          field_simp
        have hP'lt : (∏ p ∈ T', (1 + (p : ℚ)⁻¹)) < r * (m : ℚ) / ((m : ℚ) + 1) := by
          rw [hPsplit, hfac_eq] at hPlt
          have hmul : ((m : ℚ) + 1) * (∏ p ∈ T', (1 + (p : ℚ)⁻¹)) < r * (m : ℚ) := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hmq] at hPlt
            exact hPlt
          exact (lt_div_iff₀ (by positivity : (0 : ℚ) < (m : ℚ) + 1)).mpr (by linarith)
        have hm1 : 1 ≤ m := hm_pos
        have hspec := (hbranch m hm1).choose_spec.2 T' hT'card hT'pos hP'lt
        have hδm_eq : (hbranch m hm1).choose = δfn m := by
          simp only [δfn, dif_pos hm1]
        rw [hδm_eq] at hspec
        have hδm_pos : 0 < δfn m := hδfn_pos m
        have h1 : (1 + (m : ℚ)⁻¹) * (∏ p ∈ T', (1 + (p : ℚ)⁻¹)) ≤
            (1 + (m : ℚ)⁻¹) * (r * (m : ℚ) / ((m : ℚ) + 1) - δfn m) :=
          mul_le_mul_of_nonneg_left hspec (by positivity)
        have h2 : (1 + (m : ℚ)⁻¹) * (r * (m : ℚ) / ((m : ℚ) + 1) - δfn m) =
            r - (1 + (m : ℚ)⁻¹) * δfn m := by
          rw [hfac_eq]
          field_simp
        have h3 : δfn m ≤ (1 + (m : ℚ)⁻¹) * δfn m :=
          le_mul_of_one_le_left hδm_pos.le hm_factor_gt.le
        have h4 : δ ≤ δfn m := hδ_lem m hm_mem
        rw [hPsplit]
        linarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2_H2_R1.H3 := by
  intro A B K hA hB
  have hAq : (0 : ℚ) < (A : ℚ) := by exact_mod_cast hA
  have hBq : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
  let r : ℚ := (B : ℚ) / (A : ℚ)
  have hr : 0 < r := div_pos hBq hAq
  obtain ⟨δ, hδ, hgap⟩ := exists_gap K r hr
  obtain ⟨N, hN⟩ := exists_nat_gt (r / δ)
  apply (Set.finite_lt_nat N).subset
  intro a ha
  obtain ⟨T, hcard, hTpos, heq⟩ := ha
  have hprod_pos : (0 : ℚ) < ∏ p ∈ T, (p : ℚ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast hTpos p hp)
  have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have heqq : (A : ℚ) * (1 + (2 : ℚ) ^ a) * (∏ p ∈ T, (1 + (p : ℚ))) =
      (B : ℚ) * (2 : ℚ) ^ a * (∏ p ∈ T, (p : ℚ)) := by
    have h := congrArg (Nat.cast (R := ℚ)) heq
    push_cast at h
    exact h
  have hprod_div : (∏ p ∈ T, (1 + (p : ℚ))) / (∏ p ∈ T, (p : ℚ)) =
      ∏ p ∈ T, (1 + (p : ℚ)⁻¹) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (hTpos p hp).ne'
    rw [add_div, div_self hpq, one_div, add_comm]
  have hmain : (1 + ((2 : ℚ) ^ a)⁻¹) * (∏ p ∈ T, (1 + (p : ℚ)⁻¹)) = r := by
    rw [← hprod_div]
    dsimp only [r]
    have h2ne : (2 : ℚ) ^ a ≠ 0 := h2a_pos.ne'
    have hAne : (A : ℚ) ≠ 0 := hAq.ne'
    have hPne : (∏ p ∈ T, (p : ℚ)) ≠ 0 := hprod_pos.ne'
    field_simp at heqq ⊢
    linarith
  have hPpos : 0 < ∏ p ∈ T, (1 + (p : ℚ)⁻¹) := prod_pos_of_pos T hTpos
  have hinv_pos : (0 : ℚ) < ((2 : ℚ) ^ a)⁻¹ := inv_pos.mpr h2a_pos
  have hPlt : (∏ p ∈ T, (1 + (p : ℚ)⁻¹)) < r := by
    have : (∏ p ∈ T, (1 + (p : ℚ)⁻¹)) < (1 + ((2 : ℚ) ^ a)⁻¹) * (∏ p ∈ T, (1 + (p : ℚ)⁻¹)) :=
      lt_mul_of_one_lt_left hPpos (by linarith)
    linarith
  have hPle : (∏ p ∈ T, (1 + (p : ℚ)⁻¹)) ≤ r - δ := hgap T hcard hTpos hPlt
  have hstep : δ ≤ ((2 : ℚ) ^ a)⁻¹ * r := by
    have h1 : ((2 : ℚ) ^ a)⁻¹ * (∏ p ∈ T, (1 + (p : ℚ)⁻¹)) ≤ ((2 : ℚ) ^ a)⁻¹ * r :=
      mul_le_mul_of_nonneg_left hPlt.le hinv_pos.le
    linarith
  have h2a_le : (2 : ℚ) ^ a ≤ r / δ := by
    rw [le_div_iff₀ hδ]
    have := mul_le_mul_of_nonneg_left hstep h2a_pos.le
    have hcancel : (2 : ℚ) ^ a * (((2 : ℚ) ^ a)⁻¹ * r) = r := by
      rw [← mul_assoc, mul_inv_cancel₀ h2a_pos.ne', one_mul]
    linarith
  have ha_lt_2a : (a : ℚ) < (2 : ℚ) ^ a := by
    exact_mod_cast Nat.lt_two_pow_self (n := a)
  have ha_lt_N : (a : ℚ) < (N : ℚ) := lt_of_lt_of_le ha_lt_2a (h2a_le.trans hN.le)
  exact_mod_cast ha_lt_N
