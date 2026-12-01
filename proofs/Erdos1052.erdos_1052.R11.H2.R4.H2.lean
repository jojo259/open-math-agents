import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4

/-!
# Proof of `Erdos1052.erdos_1052.R11.H2.R4.H2`

Establishes the mod-10 prime-power residue restriction (`p^e % 10 ∈ {1, 3, 7}`) and
exponent congruence/parity rigidity (`e % 4 ≠ 2` when `p % 5 ∈ {2, 3}`, `Even e`
when `p % 5 = 4`) for odd prime factors of `5`-free unitary perfect numbers.
-/

private lemma pow_mod_five_of_mod (p e r : ℕ) (hp : p % 5 = r) :
    p ^ e % 5 = r ^ e % 5 := by
  rw [Nat.pow_mod, hp]

private lemma mod_five_two_three_sq (p e : ℕ) (hp : p % 5 = 2 ∨ p % 5 = 3) (he : e % 4 = 2) :
    p ^ e % 5 = 4 := by
  have hdiv : e = 4 * (e / 4) + 2 := by omega
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  rcases hp with h2 | h3
  · rw [pow_mod_five_of_mod p 4 2 h2, pow_mod_five_of_mod p 2 2 h2]
    have h16 : (2 : ℕ) ^ 4 % 5 = 1 := by decide
    have h4 : (2 : ℕ) ^ 2 % 5 = 4 := by decide
    rw [h16, h4, one_pow]; decide
  · rw [pow_mod_five_of_mod p 4 3 h3, pow_mod_five_of_mod p 2 3 h3]
    have h81 : (3 : ℕ) ^ 4 % 5 = 1 := by decide
    have h9 : (3 : ℕ) ^ 2 % 5 = 4 := by decide
    rw [h81, h9, one_pow]; decide

private lemma mod_five_four_odd (p e : ℕ) (hp : p % 5 = 4) (he : e % 2 = 1) :
    p ^ e % 5 = 4 := by
  have hdiv : e = 2 * (e / 2) + 1 := by omega
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
  rw [pow_mod_five_of_mod p 2 4 hp, hp]
  have h16 : (4 : ℕ) ^ 2 % 5 = 1 := by decide
  rw [h16, one_pow]; decide

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H2 := by
  intro n _ hnot5 hne4 p hp_erase
  have hp_mem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp_erase).2
  have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp_erase).1
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_ne5 : p ≠ 5 := fun h => hnot5 (h ▸ hp_dvd)
  have hpe_ne4 : p ^ n.factorization p % 5 ≠ 4 := hne4 p hp_mem hp_ne2
  have hp_odd : p % 2 = 1 := by
    have h2 : ¬ 2 ∣ p := fun hd =>
      hp_ne2 ((Nat.prime_dvd_prime_iff_eq (by decide) hp_prime).mp hd).symm
    omega
  have hpe_odd : p ^ n.factorization p % 2 = 1 := by
    rw [Nat.pow_mod, hp_odd, one_pow]
    rfl
  have hp_mod5_ne0 : p % 5 ≠ 0 := by
    intro h0
    have h5p : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact hp_ne5 ((Nat.prime_dvd_prime_iff_eq (by decide) hp_prime).mp h5p).symm
  have hpe_mod5_ne0 : p ^ n.factorization p % 5 ≠ 0 := by
    intro h0
    have h5pe : 5 ∣ p ^ n.factorization p := Nat.dvd_of_mod_eq_zero h0
    have h5p : 5 ∣ p := (by decide : Nat.Prime 5).dvd_of_dvd_pow h5pe
    omega
  refine ⟨?_, ?_, ?_⟩
  · omega
  · intro hp23 he2
    exact hpe_ne4 (mod_five_two_three_sq p (n.factorization p) hp23 he2)
  · intro hp4
    rw [Nat.even_iff]
    by_contra hne0
    have hodd : n.factorization p % 2 = 1 := by omega
    exact hpe_ne4 (mod_five_four_odd p (n.factorization p) hp4 hodd)
