import OMAReductions.R_Erdos1094_erdos_1094_R1_H1_R1

/-!
# Proof of `Erdos1094.erdos_1094.R1.H1.R1.H2`

Shows that for `0 < k` and `2 * k ≤ n`, if `(n.choose k).minFac > max (n / k) k`,
then `m = k * (n / k)` lies in `{n - k + 1, ..., n}` and is coprime to `n.choose k`,
forcing `m ∣ k.factorial` and hence `n ≤ k.factorial + k`.
-/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1094_erdos_1094_R1_H1_R1.H2 := by
  intro n k hk h2k hmin
  let q := n / k
  let m := k * q
  have hq_ge2 : 2 ≤ q := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hq_pos : 0 < q := by omega
  have hmod_lt : n % k < k := Nat.mod_lt n hk
  have hdiv_mod : k * q + n % k = n := Nat.div_add_mod n k
  have hm_eq : m = n - n % k := by omega
  have hm_dvd_desc : m ∣ n.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range, hm_eq]
    exact Finset.dvd_prod_of_mem (fun i => n - i) (Finset.mem_range.mpr hmod_lt)
  have hm_dvd_mul : m ∣ k.factorial * n.choose k := by
    rwa [Nat.descFactorial_eq_factorial_mul_choose] at hm_dvd_desc
  have hcop : Nat.Coprime m (n.choose k) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
    have hpm : p ∣ m := hpg.trans (Nat.gcd_dvd_left _ _)
    have hpc : p ∣ n.choose k := hpg.trans (Nat.gcd_dvd_right _ _)
    have hle_p : (n.choose k).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpc
    have hlt_k : k < p := lt_of_le_of_lt (le_max_right (n / k) k) (lt_of_lt_of_le hmin hle_p)
    have hlt_q : q < p := lt_of_le_of_lt (le_max_left (n / k) k) (lt_of_lt_of_le hmin hle_p)
    rcases hp.dvd_mul.mp hpm with hpk | hpq
    · exact absurd (Nat.le_of_dvd hk hpk) (not_le_of_gt hlt_k)
    · exact absurd (Nat.le_of_dvd hq_pos hpq) (not_le_of_gt hlt_q)
  have hm_dvd_fac : m ∣ k.factorial := hcop.dvd_of_dvd_mul_right hm_dvd_mul
  have hm_le_fac : m ≤ k.factorial := Nat.le_of_dvd (Nat.factorial_pos k) hm_dvd_fac
  omega
