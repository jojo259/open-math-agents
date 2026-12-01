import OMAReductions.R_Erdos1052_erdos_1052_R20

/-!
# Proof of `Erdos1052.erdos_1052.R20.H1`

Establishes the modulo-`5` divisibility criterion for `1 + p ^ e` (`p ≠ 5` prime)
and derives the exact `5`-adic valuation conservation law across the pentadic donor
set `D₅`, the cardinality cap `D₅.card ≤ n.factorization 5`, the vanishing criterion
`¬ 5 ∣ n ↔ D₅ = ∅`, the `a % 4 = 2 → 5 ∣ n` forcing, and the simple-`5` singleton
characterization.
-/

open scoped BigOperators

private lemma pow_mod_five_of_mod (p e r : ℕ) (hp : p % 5 = r) :
    p ^ e % 5 = r ^ e % 5 := by
  rw [Nat.pow_mod, hp]

private lemma pow_mod_five_period4 (r e : ℕ) (hr : r ^ 4 % 5 = 1) :
    r ^ e % 5 = r ^ (e % 4) % 5 := by
  have hdiv : e = 4 * (e / 4) + e % 4 := (Nat.div_add_mod e 4).symm
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hr, one_pow, Nat.one_mod, one_mul, Nat.mod_mod]

private lemma pow_mod_five_period2 (r e : ℕ) (hr : r ^ 2 % 5 = 1) :
    r ^ e % 5 = r ^ (e % 2) % 5 := by
  have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hr, one_pow, Nat.one_mod, one_mul, Nat.mod_mod]

private lemma five_dvd_one_add_pow_iff (p e : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) :
    5 ∣ 1 + p ^ e ↔ (p % 5 = 4 ∧ e % 2 = 1) ∨ ((p % 5 = 2 ∨ p % 5 = 3) ∧ e % 4 = 2) := by
  have hp_ne0 : p % 5 ≠ 0 := by
    intro h0
    have h5p : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h5p).symm
  have hcases : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rcases hcases with h1 | h2 | h3 | h4
  · rw [pow_mod_five_of_mod p e 1 h1, one_pow, h1]
    simp
  · rw [pow_mod_five_of_mod p e 2 h2, pow_mod_five_period4 2 e (by decide), h2]
    have hrem : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 := by omega
    rcases hrem with hr | hr | hr | hr <;> rw [hr] <;> simp
  · rw [pow_mod_five_of_mod p e 3 h3, pow_mod_five_period4 3 e (by decide), h3]
    have hrem : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 := by omega
    rcases hrem with hr | hr | hr | hr <;> rw [hr] <;> simp
  · rw [pow_mod_five_of_mod p e 4 h4, pow_mod_five_period2 4 e (by decide), h4]
    have hrem : e % 2 = 0 ∨ e % 2 = 1 := by omega
    rcases hrem with hr | hr <;> rw [hr] <;> simp

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R20.H1 := by
  refine ⟨fun p e hp hp5 _ => five_dvd_one_add_pow_iff p e hp hp5, ?_⟩
  intro n hpos hprod
  have hn0 : n ≠ 0 := Nat.ne_of_gt hpos
  have h5p : Nat.Prime 5 := by decide
  let D₅ := (n.primeFactors.erase 5).filter (fun p =>
    (p % 5 = 4 ∧ n.factorization p % 2 = 1) ∨
    ((p % 5 = 2 ∨ p % 5 = 3) ∧ n.factorization p % 4 = 2))
  have hD₅_sub : D₅ ⊆ n.primeFactors :=
    (Finset.filter_subset _ _).trans (Finset.erase_subset 5 n.primeFactors)
  have hD₅_pos : ∀ p ∈ D₅, 1 ≤ (1 + p ^ n.factorization p).factorization 5 := by
    intro p hp
    have hpf := Finset.mem_filter.mp hp
    have hpe := Finset.mem_erase.mp hpf.1
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpe.2
    have h5d : 5 ∣ 1 + p ^ n.factorization p :=
      (five_dvd_one_add_pow_iff p (n.factorization p) hpp hpe.1).mpr hpf.2
    exact h5p.factorization_pos_of_dvd (Nat.add_pos_left one_pos _).ne' h5d
  have hbal : n.factorization 5 = ∑ p ∈ D₅, (1 + p ^ n.factorization p).factorization 5 := by
    have hfac_eq := congrArg (fun m : ℕ => m.factorization 5) hprod
    have hrhs : (2 * n).factorization 5 = n.factorization 5 := by
      rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2), zero_add]
    have hlhs : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 5 =
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 5 := by
      rw [Nat.factorization_prod (fun p _ => (Nat.add_pos_left one_pos _).ne'),
        Finsupp.finsetSum_apply]
    rw [hlhs, hrhs] at hfac_eq
    rw [← hfac_eq]
    symm
    refine Finset.sum_subset hD₅_sub fun p hp hpnot => ?_
    have hnot5d : ¬ 5 ∣ 1 + p ^ n.factorization p := by
      by_cases hp5 : p = 5
      · subst hp5
        have hepos : 1 ≤ n.factorization 5 :=
          h5p.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
        have h5pow : 5 ∣ 5 ^ n.factorization 5 := dvd_pow_self 5 (by omega)
        intro hd
        have : 5 ∣ 1 := (Nat.dvd_add_left h5pow).mp hd
        omega
      · intro hd
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hcond := (five_dvd_one_add_pow_iff p (n.factorization p) hpp hp5).mp hd
        exact hpnot (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp5, hp⟩, hcond⟩)
    exact Nat.factorization_eq_zero_of_not_dvd hnot5d
  have hcard : D₅.card ≤ n.factorization 5 := by
    calc D₅.card = ∑ _p ∈ D₅, 1 := by simp
      _ ≤ ∑ p ∈ D₅, (1 + p ^ n.factorization p).factorization 5 :=
          Finset.sum_le_sum hD₅_pos
      _ = n.factorization 5 := hbal.symm
  have hempty : ¬ 5 ∣ n ↔ D₅ = ∅ := by
    constructor
    · intro hnot5
      have hv0 : n.factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd hnot5
      exact Finset.card_eq_zero.mp (by omega)
    · intro hE h5n
      have hv1 : 1 ≤ n.factorization 5 := h5p.factorization_pos_of_dvd hn0 h5n
      rw [hE, Finset.sum_empty] at hbal
      omega
  have htwo : padicValNat 2 n % 4 = 2 → 5 ∣ n := by
    intro hmod2
    have h2pos : 0 < padicValNat 2 n := by omega
    have h2dvd : 2 ∣ n := by
      by_contra hnd
      have := padicValNat.eq_zero_of_not_dvd hnd
      omega
    have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
    have h2fac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have h2D₅ : 2 ∈ D₅ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, h2mem⟩, ?_⟩
      right
      exact ⟨Or.inl (by decide), by omega⟩
    by_contra hnot5
    have hE := hempty.mp hnot5
    rw [hE] at h2D₅
    exact Finset.notMem_empty 2 h2D₅
  have hsingle : n.factorization 5 = 1 ↔
      ∃ p₀ : ℕ, D₅ = {p₀} ∧ (1 + p₀ ^ n.factorization p₀).factorization 5 = 1 := by
    constructor
    · intro hv1
      have hne : D₅ ≠ ∅ := by
        intro hE
        rw [hE, Finset.sum_empty] at hbal
        omega
      have hcpos : 1 ≤ D₅.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hc1 : D₅.card = 1 := by omega
      obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hc1
      refine ⟨p₀, hp₀, ?_⟩
      rw [hp₀, Finset.sum_singleton] at hbal
      omega
    · rintro ⟨p₀, hp₀, h1⟩
      rw [hbal, hp₀, Finset.sum_singleton, h1]
  exact ⟨hbal, hcard, hempty, htwo, hsingle⟩
