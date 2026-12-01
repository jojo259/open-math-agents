import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4

/-!
# Proof of `Erdos1052.erdos_1052.R11.H2.R4.H1`

Derives the `5`-adic valuation lower bound `1 ≤ n.factorization 5`, the congruence
characterization `padicValNat 2 n % 4 = 2 ↔ 5 ∣ 2 ^ padicValNat 2 n + 1`, and the
mod-5 prime-count cap directly from the exact `5`-adic valuation balance equation.
-/

open scoped BigOperators

private lemma pow_two_mod_five (a : ℕ) : 2 ^ a % 5 = 2 ^ (a % 4) % 5 := by
  have hdiv : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  have h16 : (2 : ℕ) ^ 4 % 5 = 1 := by decide
  rw [h16, one_pow, Nat.one_mod, one_mul, Nat.mod_mod]

private lemma mod_four_eq_two_iff_five_dvd (a : ℕ) : a % 4 = 2 ↔ 5 ∣ 2 ^ a + 1 := by
  have hmod : 2 ^ a % 5 = 2 ^ (a % 4) % 5 := pow_two_mod_five a
  have hrem : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
  rcases hrem with h | h | h | h <;> rw [h] <;> decide

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H1 := by
  intro n hup h5 hbal
  have hn0 : n ≠ 0 := Nat.ne_of_gt hup.2
  have h5prime : Nat.Prime 5 := by decide
  have h1 : 1 ≤ n.factorization 5 :=
    h5prime.factorization_pos_of_dvd hn0 h5
  have h2 : padicValNat 2 n % 4 = 2 ↔ 5 ∣ 2 ^ padicValNat 2 n + 1 :=
    mod_four_eq_two_iff_five_dvd (padicValNat 2 n)
  refine ⟨h1, h2, ?_⟩
  let S := (n.primeFactors.erase 2).erase 5
  let F := S.filter (fun p => p ^ n.factorization p % 5 = 4)
  have hcard : F.card ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 5 := by
    calc F.card = ∑ _p ∈ F, 1 := by simp
      _ ≤ ∑ p ∈ F, (1 + p ^ n.factorization p).factorization 5 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hmod4 : p ^ n.factorization p % 5 = 4 := (Finset.mem_filter.mp hp).2
          have hdvd5 : 5 ∣ 1 + p ^ n.factorization p := by omega
          exact h5prime.factorization_pos_of_dvd (by omega) hdvd5
      _ ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 5 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
  have h2term : (if padicValNat 2 n % 4 = 2 then 1 else 0) ≤
      (1 + 2 ^ padicValNat 2 n).factorization 5 := by
    split_ifs with hmod2
    · have hdvd5 : 5 ∣ 1 + 2 ^ padicValNat 2 n := by
        have := h2.mp hmod2
        rwa [add_comm] at this
      exact h5prime.factorization_pos_of_dvd (Nat.add_pos_left one_pos _).ne' hdvd5
    · exact Nat.zero_le _
  dsimp only [S] at hcard
  change F.card + (if padicValNat 2 n % 4 = 2 then 1 else 0) ≤ n.factorization 5
  omega
