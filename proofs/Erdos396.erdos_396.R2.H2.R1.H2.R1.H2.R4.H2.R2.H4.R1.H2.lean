import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2_H4_R1

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R4.H2.R2.H4.R1.H2`

Establishes Chebyshev's dyadic prime-counting upper bound
`m * π([2^m, 2^(m+1))) ≤ 2 * 2^m` for `m ≥ 1` by observing that for `m ≥ 2`
every prime in `[2^m, 2^(m+1))` divides `Nat.choose (2^(m+1)) (2^m) ≤ 2^(2^(m+1))`.
-/

open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2_H4_R1.H2 := by
  intro m hm
  by_cases hm1 : m = 1
  · subst hm1
    have h1 : 1 * (Finset.Ico (2 ^ 1) (2 ^ (1 + 1))).card ≤ 2 * 2 ^ 1 := by simp
    exact (Nat.mul_le_mul_left 1 (Finset.card_filter_le _ _)).trans h1
  · have hm2 : 2 ≤ m := by omega
    set N := 2 ^ m
    have h2N : 2 ^ (m + 1) = 2 * N := by
      dsimp only [N]
      rw [pow_succ']
    have hN_ge4 : 4 ≤ N := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm2
    let P := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
    have hP_mem : ∀ p ∈ P, (2 ^ m ≤ p ∧ p < 2 ^ (m + 1)) ∧ p.Prime := by
      intro p hp
      simpa only [P, Finset.mem_filter, Finset.mem_Ico] using hp
    have hdvd_choose : ∀ p ∈ P, p ∣ (2 * N).choose N := by
      intro p hp
      rcases hP_mem p hp with ⟨hIco, hprime⟩
      have hneN : p ≠ N := by
        intro hEq
        have h2p : 2 ∣ p := hEq ▸ dvd_pow_self 2 (by omega)
        have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq (by decide) hprime).mp h2p).symm
        omega
      have hNltp : N < p := by omega
      have hple2N : p ≤ 2 * N := by omega
      have hfac := Nat.choose_mul_factorial_mul_factorial (by omega : N ≤ 2 * N)
      have hsub : 2 * N - N = N := by omega
      rw [hsub] at hfac
      have hp_2N : p ∣ (2 * N).factorial := hprime.dvd_factorial.mpr hple2N
      have hp_notN : ¬ p ∣ N.factorial := fun h => by
        have := hprime.dvd_factorial.mp h
        omega
      rw [← hfac] at hp_2N
      rcases hprime.dvd_mul.mp hp_2N with h1 | h2
      · rcases hprime.dvd_mul.mp h1 with hc | hnf
        · exact hc
        · exact absurd hnf hp_notN
      · exact absurd h2 hp_notN
    have hprod_dvd : (∏ p ∈ P, p) ∣ (2 * N).choose N := by
      have hgen : ∀ S : Finset ℕ, S ⊆ P → (∏ p ∈ S, p) ∣ (2 * N).choose N := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hsub
          rw [Finset.prod_insert ha]
          have haP : a ∈ P := hsub (Finset.mem_insert_self a s)
          have hsP : s ⊆ P := fun q hq => hsub (Finset.mem_insert_of_mem hq)
          have hcop : Nat.Coprime a (∏ q ∈ s, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes (hP_mem a haP).2 (hP_mem q (hsP hq)).2).mpr
                (fun hEq => ha (hEq ▸ hq))
          exact hcop.mul_dvd_of_dvd_of_dvd (hdvd_choose a haP) (ih hsP)
      exact hgen P (Finset.Subset.refl P)
    have hchoose_pos : 0 < (2 * N).choose N := Nat.choose_pos (by omega)
    have hprod_le : ∏ p ∈ P, p ≤ (2 * N).choose N := Nat.le_of_dvd hchoose_pos hprod_dvd
    have hchoose_le : (2 * N).choose N ≤ 2 ^ (2 * N) := by
      rw [← Nat.sum_range_choose (2 * N)]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    have hpow_le : N ^ P.card ≤ ∏ p ∈ P, p := by
      calc N ^ P.card = ∏ _p ∈ P, N := by simp
        _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod' fun p hp => (hP_mem p hp).1.1
    have h2pow : 2 ^ (m * P.card) ≤ 2 ^ (2 * 2 ^ m) := by
      calc 2 ^ (m * P.card) = N ^ P.card := by dsimp only [N]; rw [pow_mul]
        _ ≤ ∏ p ∈ P, p := hpow_le
        _ ≤ (2 * N).choose N := hprod_le
        _ ≤ 2 ^ (2 * N) := hchoose_le
        _ = 2 ^ (2 * 2 ^ m) := rfl
    have hres : m * P.card ≤ 2 * 2 ^ m :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow
    convert hres
