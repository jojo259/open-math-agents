import OMAReductions.R_Erdos967_erdos_967_variants_finite_R1
import Mathlib

/-!
# Proof of `Erdos967.erdos_967.variants.finite.R1.H4`

For distinct primes `p : Fin k → ℕ` and a finite exponent set `E` with `0 ∈ E` and `f ≤ D` for all
`f ∈ E`, the polynomial `P = ∑_{f ∈ E} x^f / p^f` and its reciprocal
`Ptilde = ∑_{f ∈ E} x^(D - f) / p^f` are coprime in `MvPolynomial (Fin k) ℚ`.

Proof outline:
1. Order multi-indices `f : Fin k →₀ ℕ` by `weight p f = ∏ i, p i ^ f i`. Unique factorization
   gives injectivity and multiplicativity of `weight p`.
2. Using the monomial order `weight p`, prove multivariate Gauss's lemma over `ℤ`: if a prime `q`
   divides all coefficients of `R * S`, it divides all coefficients of `R` or of `S`.
3. Scaling `X_i ↦ p_i X_i` maps `P` to the 0-1 polynomial `∑_{f ∈ E} X^f`, while scaling
   `X_i ↦ p_i⁻¹ X_i` and multiplying by `p^D` maps `Ptilde` to the 0-1 polynomial
   `∑_{f ∈ E} X^(D - f)`.
4. Clearing denominators of any common divisor `Q` under both scalings yields primitive integer
   polynomials `R₁, R₂` dividing those 0-1 polynomials in `ℤ[X]`. Their `weight`-minimal and
   `weight`-maximal coefficients therefore have absolute value `1`.
5. Comparing `R₁` and `R₂` at the `weight`-minimum and `weight`-maximum of `Q.support` forces
   `weight p f_min = weight p f_max`, so `Q` is a monomial. Since `P.coeff 0 = 1 ≠ 0`, `Q` must be
   a nonzero constant, hence a unit.
-/

namespace Erdos967H4Proof

open Finset MvPolynomial

/-- The integer monomial weight `∏ i, p i ^ f i`. -/
private def weight {k : ℕ} (p : Fin k → ℕ) (f : Fin k →₀ ℕ) : ℕ :=
  ∏ i : Fin k, p i ^ f i

private lemma weight_pos {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime) (f : Fin k →₀ ℕ) :
    0 < weight p f :=
  Finset.prod_pos fun i _ => pow_pos (hp i).pos (f i)

private lemma weight_ne_zero {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime) (f : Fin k →₀ ℕ) :
    weight p f ≠ 0 :=
  (weight_pos hp f).ne'

private lemma weight_add {k : ℕ} (p : Fin k → ℕ) (f g : Fin k →₀ ℕ) :
    weight p (f + g) = weight p f * weight p g := by
  simp only [weight, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

private lemma weight_factorization {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (f : Fin k →₀ ℕ) :
    (weight p f).factorization = ∑ i : Fin k, f i • Finsupp.single (p i) 1 := by
  unfold weight
  rw [Nat.factorization_prod fun i _ => pow_ne_zero (f i) (hp i).ne_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.factorization_pow, (hp i).factorization]

private lemma weight_injective {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) : Function.Injective (weight p) := by
  intro f g hfg
  ext j
  have h := congrArg (fun n => n.factorization (p j)) hfg
  rw [weight_factorization hp f, weight_factorization hp g] at h
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
    mul_ite, mul_one, mul_zero] at h
  have hsum : ∀ u : Fin k →₀ ℕ,
      (∑ i : Fin k, if p i = p j then u i else 0) = u j := fun u => by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      exact if_neg (fun heq => hij (hinj heq))
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsum f, hsum g] at h
  exact h

/-- Algebra endomorphism scaling each variable `X i` by `c i`. -/
private noncomputable def scalePoly {k : ℕ} (c : Fin k → ℚ) :
    MvPolynomial (Fin k) ℚ →ₐ[ℚ] MvPolynomial (Fin k) ℚ :=
  MvPolynomial.aeval fun i => MvPolynomial.C (c i) * MvPolynomial.X i

private lemma scalePoly_monomial {k : ℕ} (c : Fin k → ℚ) (f : Fin k →₀ ℕ) (a : ℚ) :
    scalePoly c (MvPolynomial.monomial f a) =
      MvPolynomial.monomial f (a * ∏ i : Fin k, c i ^ f i) := by
  simp only [scalePoly, MvPolynomial.aeval_monomial, algebraMap_eq]
  rw [MvPolynomial.monomial_eq, map_mul, mul_assoc]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Finsupp.prod_fintype _ _ (fun _ => by simp)]
  simp only [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]

private lemma coeff_scalePoly {k : ℕ} (c : Fin k → ℚ) (Q : MvPolynomial (Fin k) ℚ)
    (f : Fin k →₀ ℕ) :
    (scalePoly c Q).coeff f = Q.coeff f * ∏ i : Fin k, c i ^ f i := by
  induction Q using MvPolynomial.induction_on' with
  | monomial g a =>
    rw [scalePoly_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp
  | add P Q ihP ihQ =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ihP, ihQ, add_mul]

/-- Unique minimum-weight term of a product of integer multivariate polynomials. -/
private lemma coeff_mul_min {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (R S : MvPolynomial (Fin k) ℤ)
    {f₀ g₀ : Fin k →₀ ℕ}
    (hf₀ : ∀ f ∈ R.support, weight p f₀ ≤ weight p f)
    (hg₀ : ∀ g ∈ S.support, weight p g₀ ≤ weight p g) :
    (R * S).coeff (f₀ + g₀) = R.coeff f₀ * S.coeff g₀ := by
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (f₀, g₀)]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_contra hnz
    have hf : x.1 ∈ R.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
    have hg : x.2 ∈ S.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
    have hle1 : weight p f₀ ≤ weight p x.1 := hf₀ x.1 hf
    have hle2 : weight p g₀ ≤ weight p x.2 := hg₀ x.2 hg
    have heq : weight p f₀ * weight p g₀ = weight p x.1 * weight p x.2 := by
      rw [← weight_add, ← weight_add, hx]
    have hpos1 : 0 < weight p f₀ := weight_pos hp f₀
    have hpos2 : 0 < weight p g₀ := weight_pos hp g₀
    have h1 : weight p f₀ = weight p x.1 := by nlinarith
    have h2 : weight p g₀ = weight p x.2 := by nlinarith
    apply hne
    exact Prod.ext (weight_injective hp hinj h1.symm) (weight_injective hp hinj h2.symm)
  · intro hmem
    simp at hmem

/-- Unique maximum-weight term of a product of integer multivariate polynomials. -/
private lemma coeff_mul_max {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (R S : MvPolynomial (Fin k) ℤ)
    {f₀ g₀ : Fin k →₀ ℕ}
    (hf₀ : ∀ f ∈ R.support, weight p f ≤ weight p f₀)
    (hg₀ : ∀ g ∈ S.support, weight p g ≤ weight p g₀) :
    (R * S).coeff (f₀ + g₀) = R.coeff f₀ * S.coeff g₀ := by
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (f₀, g₀)]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_contra hnz
    have hf : x.1 ∈ R.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz)
    have hg : x.2 ∈ S.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz)
    have hle1 : weight p x.1 ≤ weight p f₀ := hf₀ x.1 hf
    have hle2 : weight p x.2 ≤ weight p g₀ := hg₀ x.2 hg
    have heq : weight p f₀ * weight p g₀ = weight p x.1 * weight p x.2 := by
      rw [← weight_add, ← weight_add, hx]
    have hpos1 : 0 < weight p x.1 := weight_pos hp x.1
    have hpos2 : 0 < weight p x.2 := weight_pos hp x.2
    have h1 : weight p x.1 = weight p f₀ := by nlinarith
    have h2 : weight p x.2 = weight p g₀ := by nlinarith
    apply hne
    exact Prod.ext (weight_injective hp hinj h1) (weight_injective hp hinj h2)
  · intro hmem
    simp at hmem

/-- Multivariate Gauss's lemma via the injective multiplicative monomial order `weight p`. -/
private lemma gauss_prime {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {q : ℕ} (hq : q.Prime)
    (R S : MvPolynomial (Fin k) ℤ)
    (hdvd : ∀ h, (q : ℤ) ∣ (R * S).coeff h) :
    (∀ f, (q : ℤ) ∣ R.coeff f) ∨ (∀ g, (q : ℤ) ∣ S.coeff g) := by
  by_contra h
  push Not at h
  obtain ⟨⟨f₁, hf₁⟩, ⟨g₁, hg₁⟩⟩ := h
  have hf₁_mem : f₁ ∈ R.support.filter (fun f => ¬ (q : ℤ) ∣ R.coeff f) := by
    refine Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr ?_, hf₁⟩
    intro h0; exact hf₁ (h0 ▸ dvd_zero _)
  have hg₁_mem : g₁ ∈ S.support.filter (fun g => ¬ (q : ℤ) ∣ S.coeff g) := by
    refine Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr ?_, hg₁⟩
    intro h0; exact hg₁ (h0 ▸ dvd_zero _)
  obtain ⟨f₀, hf₀_mem, hf₀_min⟩ :=
    Finset.exists_min_image _ (weight p) ⟨f₁, hf₁_mem⟩
  obtain ⟨g₀, hg₀_mem, hg₀_min⟩ :=
    Finset.exists_min_image _ (weight p) ⟨g₁, hg₁_mem⟩
  have hf₀_ndvd : ¬ (q : ℤ) ∣ R.coeff f₀ := (Finset.mem_filter.mp hf₀_mem).2
  have hg₀_ndvd : ¬ (q : ℤ) ∣ S.coeff g₀ := (Finset.mem_filter.mp hg₀_mem).2
  have hsum_dvd : (q : ℤ) ∣ (R * S).coeff (f₀ + g₀) := hdvd (f₀ + g₀)
  rw [MvPolynomial.coeff_mul] at hsum_dvd
  have hsplit :
      (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (f₀ + g₀), R.coeff x.1 * S.coeff x.2) =
        R.coeff f₀ * S.coeff g₀ +
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (f₀ + g₀)).erase (f₀, g₀),
            R.coeff x.1 * S.coeff x.2 := by
    have hfg_mem : (f₀, g₀) ∈ Finset.HasAntidiagonal.antidiagonal (f₀ + g₀) := by simp
    exact (Finset.add_sum_erase _ (fun x : (Fin k →₀ ℕ) × (Fin k →₀ ℕ) => R.coeff x.1 * S.coeff x.2)
      hfg_mem).symm
  rw [hsplit] at hsum_dvd
  have hrest_dvd :
      (q : ℤ) ∣ ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (f₀ + g₀)).erase (f₀, g₀),
        R.coeff x.1 * S.coeff x.2 := by
    apply Finset.dvd_sum
    intro x hx
    have hne : x ≠ (f₀, g₀) := (Finset.mem_erase.mp hx).1
    have hadd : x.1 + x.2 = f₀ + g₀ :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
    by_cases h1 : (q : ℤ) ∣ R.coeff x.1
    · exact dvd_mul_of_dvd_left h1 _
    · by_cases h2 : (q : ℤ) ∣ S.coeff x.2
      · exact dvd_mul_of_dvd_right h2 _
      · exfalso
        have hx1_mem : x.1 ∈ R.support.filter (fun f => ¬ (q : ℤ) ∣ R.coeff f) :=
          Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr fun h0 => h1 (h0 ▸ dvd_zero _), h1⟩
        have hx2_mem : x.2 ∈ S.support.filter (fun g => ¬ (q : ℤ) ∣ S.coeff g) :=
          Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr fun h0 => h2 (h0 ▸ dvd_zero _), h2⟩
        have hle1 : weight p f₀ ≤ weight p x.1 := hf₀_min x.1 hx1_mem
        have hle2 : weight p g₀ ≤ weight p x.2 := hg₀_min x.2 hx2_mem
        have heq : weight p f₀ * weight p g₀ = weight p x.1 * weight p x.2 := by
          rw [← weight_add, ← weight_add, hadd]
        have hpos1 : 0 < weight p f₀ := weight_pos hp f₀
        have hpos2 : 0 < weight p g₀ := weight_pos hp g₀
        have hw1 : weight p f₀ = weight p x.1 := by nlinarith
        have hw2 : weight p g₀ = weight p x.2 := by nlinarith
        exact hne (Prod.ext (weight_injective hp hinj hw1.symm) (weight_injective hp hinj hw2.symm))
  have hmul_dvd : (q : ℤ) ∣ R.coeff f₀ * S.coeff g₀ := (dvd_add_left hrest_dvd).mp hsum_dvd
  have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  rcases hq_int.dvd_or_dvd hmul_dvd with h1 | h2
  · exact hf₀_ndvd h1
  · exact hg₀_ndvd h2

/-- Content of an integer multivariate polynomial: gcd of absolute values of its coefficients. -/
private noncomputable def content {k : ℕ} (R : MvPolynomial (Fin k) ℤ) : ℕ :=
  R.support.gcd fun f => (R.coeff f).natAbs

private lemma content_dvd_coeff {k : ℕ} (R : MvPolynomial (Fin k) ℤ) (f : Fin k →₀ ℕ) :
    (content R : ℤ) ∣ R.coeff f := by
  by_cases hf : f ∈ R.support
  · exact Int.natCast_dvd.mpr (Finset.gcd_dvd hf)
  · rw [MvPolynomial.notMem_support_iff.mp hf]
    exact dvd_zero _

private lemma content_pos {k : ℕ} {R : MvPolynomial (Fin k) ℤ} (hR : R ≠ 0) :
    0 < content R := by
  by_contra h0
  have hc0 : content R = 0 := by omega
  obtain ⟨f, hf⟩ := MvPolynomial.support_nonempty.mpr hR
  have hd : 0 ∣ (R.coeff f).natAbs := hc0 ▸ Finset.gcd_dvd hf
  have hcf : R.coeff f = 0 := Int.natAbs_eq_zero.mp (zero_dvd_iff.mp hd)
  exact MvPolynomial.mem_support_iff.mp hf hcf

private lemma content_eq_one_iff {k : ℕ} {R : MvPolynomial (Fin k) ℤ} (hR : R ≠ 0) :
    content R = 1 ↔ ∀ q : ℕ, q.Prime → ¬ ∀ f, (q : ℤ) ∣ R.coeff f := by
  constructor
  · intro hc q hq hall
    have hq_dvd : q ∣ content R := by
      unfold content
      rw [Finset.dvd_gcd_iff]
      intro f _
      exact Int.natCast_dvd.mp (hall f)
    rw [hc] at hq_dvd
    exact hq.not_dvd_one hq_dvd
  · intro h
    by_contra hne
    have hpos := content_pos hR
    have hgt : 1 < content R := by omega
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hgt.ne'
    apply h q hq
    intro f
    exact dvd_trans (Int.natCast_dvd_natCast.mpr hqdvd) (content_dvd_coeff R f)

private lemma content_mul_eq_one {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {R S : MvPolynomial (Fin k) ℤ}
    (hR : R ≠ 0) (hS : S ≠ 0) (hcR : content R = 1) (hcS : content S = 1) :
    content (R * S) = 1 := by
  rw [content_eq_one_iff (mul_ne_zero hR hS)]
  intro q hq hall
  rcases gauss_prime hp hinj hq R S hall with h1 | h2
  · exact (content_eq_one_iff hR).mp hcR q hq h1
  · exact (content_eq_one_iff hS).mp hcS q hq h2

/-- Scale any nonzero rational multivariate polynomial by a positive rational to get a primitive
integer multivariate polynomial. -/
private lemma exists_primitive_int {k : ℕ} (A : MvPolynomial (Fin k) ℚ) (hA : A ≠ 0) :
    ∃ (c : ℚ) (R : MvPolynomial (Fin k) ℤ),
      0 < c ∧ content R = 1 ∧ ∀ f, ((R.coeff f : ℤ) : ℚ) = c * A.coeff f := by
  classical
  let D : ℕ := ∏ f ∈ A.support, (A.coeff f).den
  have hDpos : 0 < D := Finset.prod_pos fun f _ => (A.coeff f).pos
  let A' : MvPolynomial (Fin k) ℤ :=
    ∑ f ∈ A.support, MvPolynomial.monomial f ((A.coeff f).num * ((D / (A.coeff f).den : ℕ) : ℤ))
  have hA'_coeff : ∀ f, ((A'.coeff f : ℤ) : ℚ) = (D : ℚ) * A.coeff f := by
    intro f
    simp only [A', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hf : f ∈ A.support
    · rw [Finset.sum_eq_single f]
      · simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
        have hdvd : (A.coeff f).den ∣ D := Finset.dvd_prod_of_mem _ hf
        have hden_ne : ((A.coeff f).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (A.coeff f).den_nz
        rw [Nat.cast_div hdvd hden_ne]
        calc ((A.coeff f).num : ℚ) * ((D : ℚ) / ((A.coeff f).den : ℚ))
            = (D : ℚ) * (((A.coeff f).num : ℚ) / ((A.coeff f).den : ℚ)) := by ring
          _ = (D : ℚ) * A.coeff f := by rw [Rat.num_div_den]
      · intro g _ hgf; exact if_neg hgf
      · intro hnf; exact absurd hf hnf
    · rw [Finset.sum_eq_zero]
      · simp [MvPolynomial.notMem_support_iff.mp hf]
      · intro g hg
        exact if_neg (fun heq : g = f => hf (heq ▸ hg))
  have hA'_ne : A' ≠ 0 := by
    intro h0
    apply hA
    ext f
    have h := hA'_coeff f
    rw [h0, MvPolynomial.coeff_zero, Int.cast_zero] at h
    have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
    have := (mul_eq_zero.mp h.symm).resolve_left hDne
    simpa using this
  let g : ℕ := content A'
  have hgpos : 0 < g := content_pos hA'_ne
  let R : MvPolynomial (Fin k) ℤ :=
    ∑ f ∈ A'.support, MvPolynomial.monomial f (A'.coeff f / (g : ℤ))
  have hR_coeff_mul : ∀ f, (g : ℤ) * R.coeff f = A'.coeff f := by
    intro f
    simp only [R, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hf : f ∈ A'.support
    · rw [Finset.sum_eq_single f]
      · simp only [↓reduceIte]
        exact Int.mul_ediv_cancel' (content_dvd_coeff A' f)
      · intro x _ hxf; exact if_neg hxf
      · intro hnf; exact absurd hf hnf
    · rw [Finset.sum_eq_zero]
      · simp [MvPolynomial.notMem_support_iff.mp hf]
      · intro x hx; exact if_neg (fun heq : x = f => hf (heq ▸ hx))
  have hR_coeff : ∀ f, ((R.coeff f : ℤ) : ℚ) = ((D : ℚ) / (g : ℚ)) * A.coeff f := by
    intro f
    have hgne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hgpos.ne'
    have h1 : (g : ℚ) * ((R.coeff f : ℤ) : ℚ) = (D : ℚ) * A.coeff f := by
      have hcast := congrArg (Int.cast (R := ℚ)) (hR_coeff_mul f)
      push_cast at hcast
      rw [hcast, hA'_coeff]
    field_simp [hgne]
    linarith
  have hR_ne : R ≠ 0 := by
    intro h0
    apply hA'_ne
    ext f
    have := hR_coeff_mul f
    rw [h0, MvPolynomial.coeff_zero, mul_zero] at this
    exact this.symm
  have hR_content : content R = 1 := by
    rw [content_eq_one_iff hR_ne]
    intro q hq hall
    have hqg_dvd : q * g ∣ g := by
      change q * g ∣ content A'
      unfold content
      rw [Finset.dvd_gcd_iff]
      intro f _
      have h1 : (q : ℤ) ∣ R.coeff f := hall f
      have h2 : (q : ℤ) * (g : ℤ) ∣ (g : ℤ) * R.coeff f := by
        rw [mul_comm (g : ℤ)]
        exact mul_dvd_mul_right h1 (g : ℤ)
      rw [hR_coeff_mul f] at h2
      exact Int.natCast_dvd.mp (by push_cast; exact h2)
    have hq_le : q * g ≤ g := Nat.le_of_dvd hgpos hqg_dvd
    have hq2 := hq.two_le
    nlinarith
  refine ⟨(D : ℚ) / (g : ℚ), R, div_pos (Nat.cast_pos.mpr hDpos) (Nat.cast_pos.mpr hgpos),
    hR_content, hR_coeff⟩

/-- If `A` divides a nonzero 0-1 polynomial in `ℚ[X]`, then its primitive integer multiple `R`
has `weight`-minimal and `weight`-maximal coefficients of absolute value `1`. -/
private lemma extremes_unit_of_dvd_zeroOne {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p)
    {A : MvPolynomial (Fin k) ℚ} {F : MvPolynomial (Fin k) ℤ}
    (hF_ne : F ≠ 0) (hF01 : ∀ f, F.coeff f = 0 ∨ F.coeff f = 1)
    (hdvd : A ∣ MvPolynomial.map (Int.castRingHom ℚ) F)
    {c : ℚ} {R : MvPolynomial (Fin k) ℤ}
    (hc : 0 < c) (hR_prim : content R = 1) (hRA : ∀ f, ((R.coeff f : ℤ) : ℚ) = c * A.coeff f) :
    ∀ f₀ ∈ R.support,
      ((∀ f ∈ R.support, weight p f₀ ≤ weight p f) ∨
       (∀ f ∈ R.support, weight p f ≤ weight p f₀)) →
      (R.coeff f₀).natAbs = 1 := by
  obtain ⟨B, hAB⟩ := hdvd
  have hFQ_ne : MvPolynomial.map (Int.castRingHom ℚ) F ≠ 0 := by
    intro h0
    apply hF_ne
    ext f
    have h := congrArg (MvPolynomial.coeff f) h0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at h
    exact Int.cast_eq_zero.mp h
  have hA_ne : A ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hAB; exact hFQ_ne hAB
  have hB_ne : B ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hAB; exact hFQ_ne hAB
  obtain ⟨d, S, hd, hS_prim, hSB⟩ := exists_primitive_int B hB_ne
  have hR_ne : R ≠ 0 := by
    intro h0; apply hA_ne; ext f
    have h := hRA f; rw [h0, MvPolynomial.coeff_zero, Int.cast_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc.ne'
  have hS_ne : S ≠ 0 := by
    intro h0; apply hB_ne; ext f
    have h := hSB f; rw [h0, MvPolynomial.coeff_zero, Int.cast_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hd.ne'
  have hRS_map :
      MvPolynomial.map (Int.castRingHom ℚ) (R * S) =
        MvPolynomial.C (c * d) * MvPolynomial.map (Int.castRingHom ℚ) F := by
    have hRm : MvPolynomial.map (Int.castRingHom ℚ) R = MvPolynomial.C c * A := by
      ext f; rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]; exact hRA f
    have hSm : MvPolynomial.map (Int.castRingHom ℚ) S = MvPolynomial.C d * B := by
      ext f; rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]; exact hSB f
    rw [map_mul, hRm, hSm, hAB, map_mul]
    ring
  have hcd_pos : 0 < c * d := mul_pos hc hd
  let u : ℕ := (c * d).num.natAbs
  let v : ℕ := (c * d).den
  have hv_pos : 0 < v := (c * d).pos
  have hu_pos : 0 < u := by
    have hnum_pos : 0 < (c * d).num := Rat.num_pos.mpr hcd_pos
    omega
  have hcd_eq : c * d = (u : ℚ) / (v : ℚ) := by
    have hnum_nonneg : 0 ≤ (c * d).num := (Rat.num_pos.mpr hcd_pos).le
    have hu_int : (u : ℤ) = (c * d).num := Int.natAbs_of_nonneg hnum_nonneg
    have hu_cast : (u : ℚ) = ((c * d).num : ℚ) := by
      rw [← hu_int]; push_cast; rfl
    rw [hu_cast]
    exact (Rat.num_div_den (c * d)).symm
  have hcoeff_eq : ∀ h, (v : ℤ) * (R * S).coeff h = (u : ℤ) * F.coeff h := by
    intro h
    have hq := congrArg (MvPolynomial.coeff h) hRS_map
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hcd_eq] at hq
    simp only [Int.coe_castRingHom] at hq
    have hvne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
    have hq2 : (v : ℚ) * (((R * S).coeff h : ℤ) : ℚ) = (u : ℚ) * ((F.coeff h : ℤ) : ℚ) := by
      field_simp [hvne] at hq ⊢
      linarith
    exact_mod_cast hq2
  have hRS_prim : content (R * S) = 1 := content_mul_eq_one hp hinj hR_ne hS_ne hR_prim hS_prim
  have huv : u = v := by
    have hv_dvd_u : v ∣ u := by
      obtain ⟨h₀, hh₀⟩ := MvPolynomial.support_nonempty.mpr hF_ne
      have h1 : F.coeff h₀ = 1 := (hF01 h₀).resolve_left (MvPolynomial.mem_support_iff.mp hh₀)
      have heq0 : (v : ℤ) * (R * S).coeff h₀ = (u : ℤ) := by
        simpa [h1] using hcoeff_eq h₀
      exact Int.natCast_dvd_natCast.mp ⟨(R * S).coeff h₀, heq0.symm⟩
    have hu_dvd_v : u ∣ v := by
      let g := Nat.gcd u v
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left v hu_pos
      let u' := u / g
      let v' := v / g
      have hu_eq : g * u' = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
      have hv_eq : g * v' = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
      have hcop : Nat.Coprime u' v' := Nat.coprime_div_gcd_div_gcd hg_pos
      have hu'_pos : 0 < u' := by
        by_contra h0
        have hu'0 : u' = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
        rw [hu'0, mul_zero] at hu_eq
        exact hu_pos.ne' hu_eq.symm
      have hu'_eq_one : u' = 1 := by
        by_contra hne
        have hgt : 1 < u' := Nat.lt_of_le_of_ne hu'_pos (Ne.symm hne)
        obtain ⟨q, hq, hqu'⟩ := Nat.exists_prime_and_dvd hgt.ne'
        have hq_ndvd_v' : ¬ q ∣ v' := fun hqv' =>
          hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqu' hqv')
        have hall : ∀ h, (q : ℤ) ∣ (R * S).coeff h := by
          intro h
          have heq := hcoeff_eq h
          rw [← hu_eq, ← hv_eq] at heq
          push_cast at heq
          have heq' : (v' : ℤ) * (R * S).coeff h = (u' : ℤ) * F.coeff h :=
            mul_left_cancel₀ (Int.natCast_ne_zero.mpr hg_pos.ne') (by linarith)
          have hq_mul : (q : ℤ) ∣ (v' : ℤ) * (R * S).coeff h := by
            rw [heq']
            exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hqu') _
          rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hq_mul with h1 | h2
          · exact absurd (Int.natCast_dvd_natCast.mp h1) hq_ndvd_v'
          · exact h2
        exact (content_eq_one_iff (mul_ne_zero hR_ne hS_ne)).mp hRS_prim q hq hall
      rw [← hu_eq, hu'_eq_one, mul_one]
      exact Nat.gcd_dvd_right u v
    exact Nat.dvd_antisymm hu_dvd_v hv_dvd_u
  have hRS_eq_F : R * S = F := by
    ext h
    have := hcoeff_eq h
    rw [huv] at this
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hv_pos.ne') this
  intro f₀ hf₀ hside
  rcases hside with hmin | hmax
  · obtain ⟨g₀, hg₀, hg₀_min⟩ :=
      Finset.exists_min_image S.support (weight p) (MvPolynomial.support_nonempty.mpr hS_ne)
    have hprod := coeff_mul_min hp hinj R S hmin hg₀_min
    rw [hRS_eq_F] at hprod
    have hnz : F.coeff (f₀ + g₀) ≠ 0 := by
      rw [hprod]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hf₀) (MvPolynomial.mem_support_iff.mp hg₀)
    have h1 : F.coeff (f₀ + g₀) = 1 := (hF01 (f₀ + g₀)).resolve_left hnz
    rw [h1] at hprod
    have habs : (R.coeff f₀).natAbs * (S.coeff g₀).natAbs = 1 := by
      rw [← Int.natAbs_mul, ← hprod]; rfl
    exact Nat.eq_one_of_mul_eq_one_right habs
  · obtain ⟨g₀, hg₀, hg₀_max⟩ :=
      Finset.exists_max_image S.support (weight p) (MvPolynomial.support_nonempty.mpr hS_ne)
    have hprod := coeff_mul_max hp hinj R S hmax hg₀_max
    rw [hRS_eq_F] at hprod
    have hnz : F.coeff (f₀ + g₀) ≠ 0 := by
      rw [hprod]
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hf₀) (MvPolynomial.mem_support_iff.mp hg₀)
    have h1 : F.coeff (f₀ + g₀) = 1 := (hF01 (f₀ + g₀)).resolve_left hnz
    rw [h1] at hprod
    have habs : (R.coeff f₀).natAbs * (S.coeff g₀).natAbs = 1 := by
      rw [← Int.natAbs_mul, ← hprod]; rfl
    exact Nat.eq_one_of_mul_eq_one_right habs

private lemma sub_injOn_of_le {k : ℕ} {E : Finset (Fin k →₀ ℕ)} {D : Fin k →₀ ℕ}
    (hED : ∀ f ∈ E, f ≤ D) : Set.InjOn (fun f => D - f) (E : Set (Fin k →₀ ℕ)) := by
  intro f hf g hg hfg
  ext i
  have h1 : f i ≤ D i := hED f hf i
  have h2 : g i ≤ D i := hED g hg i
  have heq : D i - f i = D i - g i := by
    simpa [Finsupp.tsub_apply] using congrArg (fun u : Fin k →₀ ℕ => u i) hfg
  omega

private theorem main_proof : OMA.R_Erdos967_erdos_967_variants_finite_R1.H4 := by
  classical
  intro k p hp hinj E D h0E hED Q hQP hQPt
  let P : MvPolynomial (Fin k) ℚ :=
    ∑ f ∈ E, MvPolynomial.monomial f (1 / ∏ i : Fin k, (p i : ℚ) ^ f i)
  let Ptilde : MvPolynomial (Fin k) ℚ :=
    ∑ f ∈ E, MvPolynomial.monomial (D - f) (1 / ∏ i : Fin k, (p i : ℚ) ^ f i)
  change Q ∣ P at hQP
  change Q ∣ Ptilde at hQPt
  let F : MvPolynomial (Fin k) ℤ := ∑ f ∈ E, MvPolynomial.monomial f (1 : ℤ)
  let G : MvPolynomial (Fin k) ℤ := ∑ f ∈ E, MvPolynomial.monomial (D - f) (1 : ℤ)
  have hF_coeff : ∀ h, F.coeff h = if h ∈ E then 1 else 0 := by
    intro h
    simp only [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hh : h ∈ E
    · rw [Finset.sum_eq_single h]
      · simp [hh]
      · intro f _ hfh; exact if_neg hfh
      · intro hnh; exact absurd hh hnh
    · rw [Finset.sum_eq_zero]
      · simp [hh]
      · intro f hf; exact if_neg (fun heq : f = h => hh (heq ▸ hf))
  have hF01 : ∀ h, F.coeff h = 0 ∨ F.coeff h = 1 := fun h => by
    rw [hF_coeff]; split_ifs <;> simp
  have hF_ne : F ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.coeff 0) h0
    rw [hF_coeff, if_pos h0E, MvPolynomial.coeff_zero] at h
    exact one_ne_zero h
  have hG_coeff : ∀ h, G.coeff h = if h ∈ E.image (fun f => D - f) then 1 else 0 := by
    intro h
    simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hh : h ∈ E.image (fun f => D - f)
    · obtain ⟨f₀, hf₀E, hf₀eq⟩ := Finset.mem_image.mp hh
      rw [Finset.sum_eq_single f₀]
      · simp [hf₀eq, hh]
      · intro f hfE hne
        exact if_neg (fun heq : D - f = h => hne (sub_injOn_of_le hED hfE hf₀E (heq.trans hf₀eq.symm)))
      · intro hnf; exact absurd hf₀E hnf
    · rw [Finset.sum_eq_zero]
      · simp [hh]
      · intro f hfE
        exact if_neg (fun heq : D - f = h => hh (Finset.mem_image.mpr ⟨f, hfE, heq⟩))
  have hG01 : ∀ h, G.coeff h = 0 ∨ G.coeff h = 1 := fun h => by
    rw [hG_coeff]; split_ifs <;> simp
  have hG_ne : G ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.coeff (D - 0)) h0
    rw [hG_coeff, if_pos (Finset.mem_image.mpr ⟨0, h0E, rfl⟩), MvPolynomial.coeff_zero] at h
    exact one_ne_zero h
  let s1 : Fin k → ℚ := fun i => (p i : ℚ)
  let s2 : Fin k → ℚ := fun i => ((p i : ℚ))⁻¹
  have hweight_cast : ∀ f : Fin k →₀ ℕ, (∏ i : Fin k, (p i : ℚ) ^ f i) = (weight p f : ℚ) := by
    intro f; simp [weight]
  have hweight_inv : ∀ f : Fin k →₀ ℕ, (∏ i : Fin k, s2 i ^ f i) = ((weight p f : ℚ))⁻¹ := by
    intro f
    simp only [s2, inv_pow, Finset.prod_inv_distrib, hweight_cast]
  have hscaleP : scalePoly s1 P = MvPolynomial.map (Int.castRingHom ℚ) F := by
    simp only [P, F, map_sum, scalePoly_monomial, MvPolynomial.map_monomial, map_one]
    apply Finset.sum_congr rfl
    intro f _
    congr 1
    have hne : (∏ i : Fin k, (p i : ℚ) ^ f i) ≠ 0 := by
      rw [hweight_cast]; exact Nat.cast_ne_zero.mpr (weight_ne_zero hp f)
    simp only [s1]
    field_simp [hne]
  have hscalePt :
      MvPolynomial.C (weight p D : ℚ) * scalePoly s2 Ptilde =
        MvPolynomial.map (Int.castRingHom ℚ) G := by
    simp only [Ptilde, G, map_sum, Finset.mul_sum, scalePoly_monomial,
      MvPolynomial.map_monomial, map_one, MvPolynomial.C_mul_monomial]
    apply Finset.sum_congr rfl
    intro f hfE
    congr 1
    rw [hweight_cast, hweight_inv]
    have haddD : f + (D - f) = D := add_tsub_cancel_of_le (hED f hfE)
    have hwD : (weight p D : ℚ) = (weight p f : ℚ) * (weight p (D - f) : ℚ) := by
      conv_lhs => rw [← haddD]
      rw [weight_add, Nat.cast_mul]
    have hwf : (weight p f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (weight_ne_zero hp f)
    have hwdf : (weight p (D - f) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (weight_ne_zero hp (D - f))
    rw [hwD]
    field_simp [hwf, hwdf]
  let Q₁ : MvPolynomial (Fin k) ℚ := scalePoly s1 Q
  let Q₂ : MvPolynomial (Fin k) ℚ := scalePoly s2 Q
  have hQ₁_dvd : Q₁ ∣ MvPolynomial.map (Int.castRingHom ℚ) F := by
    rw [← hscaleP]; exact map_dvd (scalePoly s1) hQP
  have hQ₂_dvd : Q₂ ∣ MvPolynomial.map (Int.castRingHom ℚ) G := by
    rw [← hscalePt]
    exact dvd_mul_of_dvd_right (map_dvd (scalePoly s2) hQPt) _
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hP0 : P = 0 := zero_dvd_iff.mp (h0 ▸ hQP)
    have hF0 : MvPolynomial.map (Int.castRingHom ℚ) F = 0 := by
      rw [← hscaleP, hP0, map_zero]
    apply hF_ne
    ext f
    have h := congrArg (MvPolynomial.coeff f) hF0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at h
    exact Int.cast_eq_zero.mp h
  have hQ₁_coeff : ∀ f, Q₁.coeff f = Q.coeff f * (weight p f : ℚ) := fun f => by
    simp only [Q₁, coeff_scalePoly, s1, hweight_cast]
  have hQ₂_coeff : ∀ f, Q₂.coeff f = Q.coeff f * ((weight p f : ℚ))⁻¹ := fun f => by
    simp only [Q₂, coeff_scalePoly, hweight_inv]
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro h0; apply hQ_ne; ext f
    have h := hQ₁_coeff f; rw [h0, MvPolynomial.coeff_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (Nat.cast_ne_zero.mpr (weight_ne_zero hp f))
  have hQ₂_ne : Q₂ ≠ 0 := by
    intro h0; apply hQ_ne; ext f
    have h := hQ₂_coeff f; rw [h0, MvPolynomial.coeff_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (inv_ne_zero (Nat.cast_ne_zero.mpr (weight_ne_zero hp f)))
  obtain ⟨c₁, R₁, hc₁, hR₁_prim, hR₁Q₁⟩ := exists_primitive_int Q₁ hQ₁_ne
  obtain ⟨c₂, R₂, hc₂, hR₂_prim, hR₂Q₂⟩ := exists_primitive_int Q₂ hQ₂_ne
  have hsupp₁ : R₁.support = Q.support := by
    ext f
    simp only [MvPolynomial.mem_support_iff]
    constructor
    · intro hR hQ
      apply hR
      have h := hR₁Q₁ f
      rw [hQ₁_coeff, hQ, zero_mul, mul_zero] at h
      exact Int.cast_eq_zero.mp h
    · intro hQ hR
      have h := hR₁Q₁ f
      rw [hR, Int.cast_zero, hQ₁_coeff] at h
      have hne : c₁ * (Q.coeff f * (weight p f : ℚ)) ≠ 0 :=
        mul_ne_zero hc₁.ne' (mul_ne_zero hQ (Nat.cast_ne_zero.mpr (weight_ne_zero hp f)))
      exact hne h.symm
  have hsupp₂ : R₂.support = Q.support := by
    ext f
    simp only [MvPolynomial.mem_support_iff]
    constructor
    · intro hR hQ
      apply hR
      have h := hR₂Q₂ f
      rw [hQ₂_coeff, hQ, zero_mul, mul_zero] at h
      exact Int.cast_eq_zero.mp h
    · intro hQ hR
      have h := hR₂Q₂ f
      rw [hR, Int.cast_zero, hQ₂_coeff] at h
      have hne : c₂ * (Q.coeff f * ((weight p f : ℚ))⁻¹) ≠ 0 :=
        mul_ne_zero hc₂.ne' (mul_ne_zero hQ (inv_ne_zero (Nat.cast_ne_zero.mpr (weight_ne_zero hp f))))
      exact hne h.symm
  obtain ⟨f_min, hf_min_mem, hf_min⟩ :=
    Finset.exists_min_image Q.support (weight p) (MvPolynomial.support_nonempty.mpr hQ_ne)
  obtain ⟨f_max, hf_max_mem, hf_max⟩ :=
    Finset.exists_max_image Q.support (weight p) (MvPolynomial.support_nonempty.mpr hQ_ne)
  have hR₁_min : (R₁.coeff f_min).natAbs = 1 :=
    extremes_unit_of_dvd_zeroOne hp hinj hF_ne hF01 hQ₁_dvd hc₁ hR₁_prim hR₁Q₁ f_min
      (hsupp₁.symm ▸ hf_min_mem) (Or.inl fun f hf => hf_min f (hsupp₁ ▸ hf))
  have hR₁_max : (R₁.coeff f_max).natAbs = 1 :=
    extremes_unit_of_dvd_zeroOne hp hinj hF_ne hF01 hQ₁_dvd hc₁ hR₁_prim hR₁Q₁ f_max
      (hsupp₁.symm ▸ hf_max_mem) (Or.inr fun f hf => hf_max f (hsupp₁ ▸ hf))
  have hR₂_min : (R₂.coeff f_min).natAbs = 1 :=
    extremes_unit_of_dvd_zeroOne hp hinj hG_ne hG01 hQ₂_dvd hc₂ hR₂_prim hR₂Q₂ f_min
      (hsupp₂.symm ▸ hf_min_mem) (Or.inl fun f hf => hf_min f (hsupp₂ ▸ hf))
  have hR₂_max : (R₂.coeff f_max).natAbs = 1 :=
    extremes_unit_of_dvd_zeroOne hp hinj hG_ne hG01 hQ₂_dvd hc₂ hR₂_prim hR₂Q₂ f_max
      (hsupp₂.symm ▸ hf_max_mem) (Or.inr fun f hf => hf_max f (hsupp₂ ▸ hf))
  have hratio : ∀ f, (R₁.coeff f).natAbs = 1 → (R₂.coeff f).natAbs = 1 →
      c₂ = c₁ * (weight p f : ℚ) ^ 2 := by
    intro f h1 h2
    have habs1 : |((R₁.coeff f : ℤ) : ℚ)| = 1 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, h1]; simp
    have habs2 : |((R₂.coeff f : ℤ) : ℚ)| = 1 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, h2]; simp
    have hwp : |(weight p f : ℚ)| = (weight p f : ℚ) :=
      abs_of_pos (Nat.cast_pos.mpr (weight_pos hp f))
    rw [hR₁Q₁ f, hQ₁_coeff f, abs_mul, abs_mul, abs_of_pos hc₁, hwp] at habs1
    rw [hR₂Q₂ f, hQ₂_coeff f, abs_mul, abs_mul, abs_of_pos hc₂, abs_inv, hwp] at habs2
    have hwf : (weight p f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (weight_ne_zero hp f)
    have hq_ne : |Q.coeff f| ≠ 0 := by
      intro h0; rw [h0, zero_mul, mul_zero] at habs1; exact zero_ne_one habs1
    have hmul : c₂ * |Q.coeff f| = (weight p f : ℚ) := by
      field_simp [hwf] at habs2; linarith
    have hmul2 : c₁ * |Q.coeff f| * (weight p f : ℚ) ^ 2 = (weight p f : ℚ) := by
      calc c₁ * |Q.coeff f| * (weight p f : ℚ) ^ 2
          = (c₁ * (|Q.coeff f| * (weight p f : ℚ))) * (weight p f : ℚ) := by ring
        _ = 1 * (weight p f : ℚ) := by rw [habs1]
        _ = (weight p f : ℚ) := one_mul _
    have hlin : c₂ * |Q.coeff f| = c₁ * (weight p f : ℚ) ^ 2 * |Q.coeff f| := by linarith
    exact mul_right_cancel₀ hq_ne hlin
  have hsq : c₁ * (weight p f_min : ℚ) ^ 2 = c₁ * (weight p f_max : ℚ) ^ 2 := by
    rw [← hratio f_min hR₁_min hR₂_min, ← hratio f_max hR₁_max hR₂_max]
  have hwsq : (weight p f_min : ℚ) ^ 2 = (weight p f_max : ℚ) ^ 2 :=
    mul_left_cancel₀ hc₁.ne' hsq
  have hw_eq : weight p f_min = weight p f_max := by
    have hnat : (weight p f_min) ^ 2 = (weight p f_max) ^ 2 := by exact_mod_cast hwsq
    nlinarith [weight_pos hp f_min, weight_pos hp f_max]
  have hQ_supp_sub : ∀ f ∈ Q.support, f = f_min := by
    intro f hf
    have h1 := hf_min f hf
    have h2 := hf_max f hf
    have hweq : weight p f = weight p f_min := by omega
    exact weight_injective hp hinj hweq
  obtain ⟨B, hQB⟩ := hQP
  have hP0 : P.coeff 0 = 1 := by
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro f _ hf0; simp [hf0]
    · intro h0; exact absurd h0E h0
  have hQ0_ne : Q.coeff 0 ≠ 0 := by
    have h0 := congrArg (MvPolynomial.coeff 0) hQB
    rw [hP0, MvPolynomial.coeff_mul] at h0
    have hant : Finset.HasAntidiagonal.antidiagonal (0 : Fin k →₀ ℕ) = {(0, 0)} := by
      ext ⟨a, b⟩
      simp
    rw [hant, Finset.sum_singleton] at h0
    exact left_ne_zero_of_mul (h0 ▸ one_ne_zero)
  have hf_min_zero : f_min = 0 :=
    (hQ_supp_sub 0 (MvPolynomial.mem_support_iff.mpr hQ0_ne)).symm
  have hQ_eq_C : Q = MvPolynomial.C (Q.coeff 0) := by
    ext f
    rw [MvPolynomial.coeff_C]
    split_ifs with hf
    · subst hf; rfl
    · by_contra hne
      have hfmem : f ∈ Q.support := MvPolynomial.mem_support_iff.mpr hne
      have := hQ_supp_sub f hfmem
      rw [hf_min_zero] at this
      exact hf this.symm
  rw [hQ_eq_C]
  exact RingHom.isUnit_map MvPolynomial.C (isUnit_iff_ne_zero.mpr hQ0_ne)

end Erdos967H4Proof

theorem OMA.solution : OMA.R_Erdos967_erdos_967_variants_finite_R1.H4 :=
  Erdos967H4Proof.main_proof
