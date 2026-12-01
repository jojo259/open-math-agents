import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2_H2_R1

/-! Proof of `Erdos1052.erdos_1052.R2.H2.R18.H2.R2.H2.R1.H2`:
splitting the unitary divisor sum at the full power of two. -/

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2_H2_R1.H2 := by
  intro m a hm ha
  dsimp only
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have h2a0 : 2 ^ a ≠ 0 := by positivity
  have h2ndvd : ¬ 2 ∣ m := by
    intro h
    obtain ⟨k, rfl⟩ := hm
    omega
  have h2notmem : 2 ∉ m.primeFactors := by
    intro h
    exact h2ndvd (Nat.dvd_of_mem_primeFactors h)
  have hpf2a : (2 ^ a).primeFactors = {2} := by
    ext q
    simp only [Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hdvd, _⟩
      exact ((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow hdvd)).resolve_left hq.ne_one
    · rintro rfl
      exact ⟨Nat.prime_two, dvd_pow_self 2 ha.ne', h2a0⟩
  have hpf : (2 ^ a * m).primeFactors = insert 2 m.primeFactors := by
    rw [Nat.primeFactors_mul h2a0 hm0, hpf2a, Finset.singleton_union]
  have hfac_mul : (2 ^ a * m).factorization = (2 ^ a).factorization + m.factorization :=
    Nat.factorization_mul h2a0 hm0
  have hfac2 : (2 ^ a * m).factorization 2 = a := by
    rw [hfac_mul, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two, mul_one,
      Nat.factorization_eq_zero_of_not_dvd h2ndvd, add_zero]
  rw [hpf, Finset.prod_insert h2notmem, hfac2]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hq_ne : q ≠ 2 := fun h => h2notmem (h ▸ hq)
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_ndvd2 : ¬ q ∣ 2 := fun hd =>
    hq_ne ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq_prime.ne_one)
  have hfacq : (2 ^ a * m).factorization q = m.factorization q := by
    rw [hfac_mul, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hq_ndvd2, mul_zero, zero_add]
  rw [hfacq]
