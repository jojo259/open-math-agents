import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R3

/-!
# Proof of `Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4.H2.R3.H1`

Establishes the multiplicative unitary-divisor sum identity
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`
for any unitary perfect number `n` by expanding the product over the powerset
of `n.primeFactors` and exhibiting a bijection with the unitary divisors of `n`.
-/

open scoped BigOperators

private lemma prod_primeFactors_pow_factorization {m : ℕ} (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
  have h := Nat.prod_factorization_pow_eq_self hm
  simpa [Finsupp.prod, Nat.support_factorization] using h

private lemma prime_dvd_prod_pow_iff {n : ℕ} (S : Finset ℕ) (hS : S ⊆ n.primeFactors)
    {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ q ∈ S, q ^ n.factorization q) ↔ p ∈ S := by
  constructor
  · intro hd
    obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hS hqS)
    have hpq' : p ∣ q := hp.dvd_of_dvd_pow hpq
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq'
    rwa [hpeq]
  · intro hpS
    have hmem : p ∈ n.primeFactors := hS hpS
    have hpos : 0 < n.factorization p := by
      have hne : n.factorization p ≠ 0 := by
        rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
      omega
    have h1 : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
    exact h1.trans (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hpS)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R3.H1 := by
  intro n ⟨hsum, hpos⟩
  have hn0 : n ≠ 0 := Nat.ne_of_gt hpos
  let U : Finset ℕ := insert n (Erdos1052.properUnitaryDivisors n)
  have hnotmem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have hsumU : ∑ d ∈ U, d = 2 * n := by
    rw [Finset.sum_insert hnotmem, hsum]
    omega
  have hmemU : ∀ d : ℕ, d ∈ U ↔ d ∣ n ∧ d.Coprime (n / d) := by
    intro d
    simp only [U, Finset.mem_insert, Erdos1052.properUnitaryDivisors, Finset.mem_filter,
      Finset.mem_Ico]
    constructor
    · rintro (rfl | ⟨_, hd, hcop⟩)
      · exact ⟨dvd_refl _, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right _⟩
      · exact ⟨hd, hcop⟩
    · rintro ⟨hd, hcop⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
      have hdle : d ≤ n := Nat.le_of_dvd hpos hd
      rcases lt_or_eq_of_le hdle with hlt | rfl
      · exact Or.inr ⟨⟨hdpos, hlt⟩, hd, hcop⟩
      · exact Or.inl rfl
  rw [← hsumU, Finset.prod_one_add]
  refine Finset.sum_nbij (fun S => ∏ p ∈ S, p ^ n.factorization p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [hmemU]
    let d := ∏ p ∈ S, p ^ n.factorization p
    let e := ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p
    have hmul : d * e = n := by
      dsimp only [d, e]
      rw [mul_comm, Finset.prod_sdiff hS]
      exact prod_primeFactors_pow_factorization hn0
    have hdpos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with hd0 | hdp
      · rw [hd0, zero_mul] at hmul; exact absurd hmul.symm hn0
      · exact hdp
    have hdvd : d ∣ n := ⟨e, hmul.symm⟩
    have hdiv : n / d = e := by
      rw [← hmul, Nat.mul_div_cancel_left e hdpos]
    refine ⟨hdvd, ?_⟩
    rw [hdiv]
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hS hp)
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hne : p ≠ q := by
      intro hEq
      subst hEq
      exact (Finset.mem_sdiff.mp hq).2 hp
    exact ((Nat.coprime_primes hpp hqp).mpr hne).pow _ _
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    dsimp only at heq
    ext p
    by_cases hp : p.Prime
    · rw [← prime_dvd_prod_pow_iff S₁ hS₁ hp, heq, prime_dvd_prod_pow_iff S₂ hS₂ hp]
    · constructor
      · intro h; exact absurd (Nat.prime_of_mem_primeFactors (hS₁ h)) hp
      · intro h; exact absurd (Nat.prime_of_mem_primeFactors (hS₂ h)) hp
  · intro d hd
    rw [Finset.mem_coe, hmemU] at hd
    rcases hd with ⟨hdvd, hcop⟩
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hpos
    have hd0 : d ≠ 0 := Nat.ne_of_gt hdpos
    have hnd0 : n / d ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hdvd
      rw [h0, mul_zero] at this
      exact hn0 this.symm
    refine ⟨d.primeFactors, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_powerset]
      exact Nat.primeFactors_mono hdvd hn0
    · have hfac : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hnotdvd : ¬ p ∣ n / d := fun h =>
          hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        rw [← hmul, Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnotdvd, add_zero]
      dsimp only
      rw [Finset.prod_congr rfl (fun p hp => by rw [hfac p hp])]
      exact prod_primeFactors_pow_factorization hd0
