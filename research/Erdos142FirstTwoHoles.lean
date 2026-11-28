import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# Extremal sets at the first two-hole boundary

For even progression length 2l, the interval [1,4l-1] requires two holes.
There are exactly three times (l+1 choose 2) minimum two-hole sets.
-/

namespace Erdos142FirstTwoHoles

open Finset

private lemma ap_free_iff {k : ℕ} (hk : 1 < k) (S : Finset ℕ) :
    (S : Set ℕ).IsAPOfLengthFree k ↔
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h
    rintro ⟨a, d, hd, hmem⟩
    let T := (range k).image fun i => a + i * d
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y hxy
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hxy)
    have hcard : T.card = k := by simp [T, card_image_of_injective _ hinj]
    have hsub : (T : Set ℕ) ⊆ S := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact hmem i (mem_range.mp hi)
    have hap : (T : Set ℕ).IsAPOfLength k := by
      refine ⟨a, d, by simp [hcard], ?_⟩
      ext x
      simp [T]
    exact (not_le_of_gt hk) (by exact_mod_cast h _ hsub hap)
  · intro h T hsub
    rintro ⟨a, d, hcard, hap⟩
    have hd : 0 < d := by
      by_contra! hn
      have he : d = 0 := by omega
      have ha : T = {a} := by
        ext x
        rw [hap]
        have hex : ∃ i : ℕ, i < k := ⟨0, by omega⟩
        simp [he, hex, eq_comm]
      change T.encard = (k : ℕ∞) at hcard
      rw [ha, Set.encard_singleton] at hcard
      have heq : 1 = k := by exact_mod_cast hcard
      omega
    exact (h ⟨a, d, hd, fun i hi => hsub (by
      rw [hap]
      exact ⟨i, by exact_mod_cast hi, by simp⟩)⟩).elim

/-- Every positive-step length-k progression in the interval meets the holes. -/
def Hits (k N : ℕ) (H : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 1 ≤ a → 0 < d → a + (k - 1) * d ≤ N →
    ∃ i < k, a + i * d ∈ H

private lemma free_iff_hits {k N : ℕ} (hk : 2 ≤ k) (H : Finset ℕ) :
    ((Icc 1 N \ H : Finset ℕ) : Set ℕ).IsAPOfLengthFree k ↔ Hits k N H := by
  rw [ap_free_iff (by omega)]
  constructor
  · intro h a d ha hd hlast
    by_contra! hnone
    refine h ⟨a, d, hd, fun i hi => mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩,
      hnone i hi⟩⟩
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right d (show i ≤ k - 1 by omega)) a).trans hlast
  · intro h
    rintro ⟨a, d, hd, hm⟩
    have hfirst : 1 ≤ a := (mem_Icc.mp (mem_sdiff.mp (by simpa using hm 0 (by omega))).1).1
    have hlast := (mem_Icc.mp (mem_sdiff.mp (hm (k - 1) (by omega))).1).2
    obtain ⟨i, hi, hhole⟩ := h a d hfirst hd hlast
    exact (mem_sdiff.mp (hm i hi)).2 hhole

/-- The two holes must straddle the center, be at most k apart, and hit the odd lane. -/
theorem pair_hits_iff {k p q : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) (hq : q ≤ 2*k-1)
    (hpq : p ≤ q) :
    Hits k (2*k-1) {p,q} ↔
      p ≤ k ∧ k ≤ q ∧ q - p ≤ k ∧ (p % 2 = 1 ∨ q % 2 = 1) := by
  constructor
  · intro h
    obtain ⟨i, hi, hfirst⟩ := h 1 1 (by omega) (by omega) (by omega)
    simp only [mul_one, mem_insert, mem_singleton] at hfirst
    have hple : p ≤ k := by rcases hfirst with he | he <;> omega
    obtain ⟨j, hj, hlast⟩ := h k 1 (by omega) (by omega) (by omega)
    simp only [mul_one, mem_insert, mem_singleton] at hlast
    have hql : k ≤ q := by rcases hlast with he | he <;> omega
    have hgap : q - p ≤ k := by
      by_contra! hgap
      obtain ⟨t, ht, hmid⟩ := h (p+1) 1 (by omega) (by omega) (by omega)
      simp only [mul_one, mem_insert, mem_singleton] at hmid
      rcases hmid with he | he <;> omega
    obtain ⟨t, ht, hodd⟩ := h 1 2 (by omega) (by omega) (by omega)
    simp only [mem_insert, mem_singleton] at hodd
    refine ⟨hple, hql, hgap, ?_⟩
    rcases hodd with he | he <;> omega
  · rintro ⟨hple, hql, hgap, hodd⟩ a d ha hd hlast
    have hd2 : d ≤ 2 := by
      by_contra! h3
      have hle := Nat.mul_le_mul_left (k-1) (show 3 ≤ d by omega)
      omega
    rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
    · have hak : a ≤ k := by omega
      by_cases hap : a ≤ p
      · refine ⟨p-a, by omega, ?_⟩
        exact mem_insert.mpr (Or.inl (by omega))
      · refine ⟨q-a, by omega, ?_⟩
        exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by omega)))
    · have ha1 : a = 1 := by omega
      subst a
      rcases hodd with ho | ho
      · refine ⟨p/2, by omega, ?_⟩
        simp [show 1+(p/2)*2=p by omega]
      · refine ⟨q/2, by omega, ?_⟩
        simp [show 1+(q/2)*2=q by omega]

private def window (l : ℕ) := Icc 1 (4*l-1)

private lemma card_window (l : ℕ) : (window l).card = 4*l-1 := Nat.card_Icc 1 _

private lemma holes_subset {l p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q ≤ 4*l-1) :
    ({p,q} : Finset ℕ) ⊆ window l := by
  intro a ha
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl <;> exact mem_Icc.mpr (by omega)

/-- A single hole cannot meet both endpoint intervals and the odd progression. -/
private lemma not_hits_singleton {l p : ℕ} (hl : 0 < l) (hp : p ∈ window l) :
    ¬ Hits (2*l) (4*l-1) {p} := by
  have hr : 2*(2*l)-1 = 4*l-1 := by omega
  obtain ⟨hp1, hpN⟩ := mem_Icc.mp hp
  intro h
  have h' : Hits (2*l) (2*(2*l)-1) {p,p} := by simpa [hr] using h
  have hpair := (pair_hits_iff (k := 2*l) (by omega) hp1 (by omega) le_rfl).mp h'
  omega

/-- The maximum size at the boundary is the interval length minus two. -/
theorem maxCard_first_two_holes (l : ℕ) (hl : 0 < l) :
    Set.IsAPOfLengthFree.maxCard (2*l) (4*l-1) = 4*l-3 := by
  change sSup {Finset.card S | (S : Finset ℕ) (_ : S ⊆ window l)
    (_ : (S : Set ℕ).IsAPOfLengthFree (2*l))} = _
  apply IsGreatest.csSup_eq
  constructor
  · let H : Finset ℕ := {2*l-1, 2*l}
    have hH : H ⊆ window l := holes_subset (by omega) (by omega) (by omega)
    have hc : H.card = 2 := by simp [H, show 2*l-1 ≠ 2*l by omega]
    have hr : 2*(2*l)-1 = 4*l-1 := by omega
    have hit : Hits (2*l) (4*l-1) H := by
      rw [← hr]
      exact (pair_hits_iff (by omega) (by omega) (by omega) (by omega)).mpr
        ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
    refine ⟨window l \ H, sdiff_subset, (free_iff_hits (k := 2*l) (by omega) H).mpr hit, ?_⟩
    rw [card_sdiff_of_subset hH, card_window, hc]
    omega
  · rintro _ ⟨S, hS, hfree, rfl⟩
    by_contra! hlarge
    let H := window l \ S
    have hc : H.card ≤ 1 := by
      change (window l \ S).card ≤ 1
      rw [card_sdiff_of_subset hS, card_window]
      omega
    have hhit : Hits (2*l) (4*l-1) H :=
      (free_iff_hits (by omega) H).mp (by
        change ((window l \ (window l \ S) : Finset ℕ) : Set ℕ).IsAPOfLengthFree (2*l)
        rwa [Finset.sdiff_sdiff_eq_self hS])
    by_cases hempty : H.card = 0
    · have he : H = ∅ := card_eq_zero.mp hempty
      rw [he] at hhit
      obtain ⟨i, _, hi⟩ := hhit 1 1 (by omega) (by omega) (by omega)
      exact notMem_empty _ hi
    · obtain ⟨p, hp⟩ := card_eq_one.mp (by omega : H.card = 1)
      have hp' : p ∈ window l := sdiff_subset (by rw [hp]; simp : p ∈ H)
      exact not_hits_singleton hl hp' (hp ▸ hhit)

private def triangle (l : ℕ) : Finset (ℕ × ℕ) :=
  ((range (l+1)).product (range (l+1))).filter fun z => z.1 < z.2

private def flags : Finset (ℕ × ℕ) := ((range 2).product (range 2)).erase (0,0)

private def domain (l : ℕ) := (triangle l).product flags

private lemma mem_domain {l u v e f : ℕ} :
    ((u,v),(e,f)) ∈ domain l ↔ u < v ∧ v ≤ l ∧ e ≤ 1 ∧ f ≤ 1 ∧ (e = 1 ∨ f = 1) := by
  simp only [domain, triangle, flags, product_eq_sprod, mem_product, mem_filter, mem_range,
    mem_erase]
  have h : (e,f) ≠ (0,0) ↔ e ≠ 0 ∨ f ≠ 0 := by
    constructor
    · intro hne
      by_contra! heq
      exact hne (Prod.ext heq.1 heq.2)
    · rintro (he | hf) heq
      · exact he (congrArg Prod.fst heq)
      · exact hf (congrArg Prod.snd heq)
  rw [h]
  omega

private def pair (l : ℕ) (z : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (2*l-(2*z.1.1+z.2.1), 2*l+(2*(l-z.1.2)+z.2.2))

private def decode (l : ℕ) (z : (ℕ × ℕ) × (ℕ × ℕ)) :=
  window l \ {(pair l z).1, (pair l z).2}

private lemma pair_bounds {l : ℕ} {z : (ℕ × ℕ) × (ℕ × ℕ)} (hz : z ∈ domain l) :
    let (p,q) := pair l z
    1 ≤ p ∧ p < q ∧ q ≤ 4*l-1 ∧
      p ≤ 2*l ∧ 2*l ≤ q ∧ q-p ≤ 2*l ∧ (p%2=1 ∨ q%2=1) := by
  rcases z with ⟨⟨u,v⟩,⟨e,f⟩⟩
  obtain ⟨hu, hv, he, hf, hpos⟩ := mem_domain.mp hz
  dsimp [pair]
  omega

private lemma decode_injective (l : ℕ) : Set.InjOn (decode l) (domain l : Set _) := by
  rintro ⟨⟨u,v⟩,⟨e,f⟩⟩ hz ⟨⟨u',v'⟩,⟨e',f'⟩⟩ hz' eq
  let p := (pair l ((u,v),(e,f))).1
  let q := (pair l ((u,v),(e,f))).2
  let p' := (pair l ((u',v'),(e',f'))).1
  let q' := (pair l ((u',v'),(e',f'))).2
  obtain ⟨hp, hpq, hq, rest⟩ := pair_bounds (mem_coe.mp hz)
  obtain ⟨hp', hpq', hq', rest'⟩ := pair_bounds (mem_coe.mp hz')
  have hsub : ({p,q} : Finset ℕ) ⊆ window l := holes_subset hp hpq.le hq
  have hsub' : ({p',q'} : Finset ℕ) ⊆ window l := holes_subset hp' hpq'.le hq'
  have hset := congrArg (fun S : Finset ℕ => window l \ S) eq
  change window l \ (window l \ {p,q}) = window l \ (window l \ {p',q'}) at hset
  rw [Finset.sdiff_sdiff_eq_self hsub, Finset.sdiff_sdiff_eq_self hsub'] at hset
  have ha : p = p' ∨ p = q' := by
    have h : p ∈ ({p',q'} : Finset ℕ) := hset ▸ (by simp : p ∈ ({p,q} : Finset ℕ))
    simpa only [mem_insert, mem_singleton] using h
  have hb : q = p' ∨ q = q' := by
    have h : q ∈ ({p',q'} : Finset ℕ) := hset ▸ (by simp : q ∈ ({p,q} : Finset ℕ))
    simpa only [mem_insert, mem_singleton] using h
  change p < q at hpq
  change p' < q' at hpq'
  have hpp : p = p' := by omega
  have hqq : q = q' := by omega
  obtain ⟨hu, hv, he, hf, _⟩ := mem_domain.mp (mem_coe.mp hz)
  obtain ⟨hu', hv', he', hf', _⟩ := mem_domain.mp (mem_coe.mp hz')
  change 2*l-(2*u+e) = 2*l-(2*u'+e') at hpp
  change 2*l+(2*(l-v)+f) = 2*l+(2*(l-v')+f') at hqq
  have hut : u = u' := by omega
  have hvt : v = v' := by omega
  have het : e = e' := by omega
  have hft : f = f' := by omega
  exact Prod.ext (Prod.ext hut hvt) (Prod.ext het hft)

/-- Finite family of maximum progression-free sets at the first even boundary. -/
noncomputable def extremalSets (l : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (window l).powerset.filter fun S =>
    S.card = Set.IsAPOfLengthFree.maxCard (2*l) (4*l-1) ∧
      (S : Set ℕ).IsAPOfLengthFree (2*l)

private lemma extremal_eq_image (l : ℕ) (hl : 0 < l) :
    extremalSets l = (domain l).image (decode l) := by
  classical
  ext S
  simp only [extremalSets, mem_filter, mem_powerset, mem_image, maxCard_first_two_holes l hl]
  have hr : 2*(2*l)-1 = 4*l-1 := by omega
  constructor
  · rintro ⟨hS, hc, hf⟩
    let H := window l \ S
    have hcardH : H.card = 2 := by
      change (window l \ S).card = 2
      rw [card_sdiff_of_subset hS, card_window, hc]
      omega
    obtain ⟨p,q,hlt,hH⟩ : ∃ p q, p < q ∧ H = {p,q} := by
      obtain ⟨p,q,hne,hH⟩ := card_eq_two.mp hcardH
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ⟨p,q,hlt,hH⟩
      · exact ⟨q,p,hlt,hH.trans (Finset.pair_comm p q)⟩
    have hpq := hlt.le
    have hsub : ({p,q} : Finset ℕ) ⊆ window l := hH ▸ sdiff_subset
    have hp0 : p ∈ window l := hsub (by simp)
    have hq0 : q ∈ window l := hsub (by simp)
    have hp := (mem_Icc.mp hp0).1
    have hq := (mem_Icc.mp hq0).2
    have hdec : window l \ {p,q} = S := by rw [← hH]; exact Finset.sdiff_sdiff_eq_self hS
    have hh : Hits (2*l) (2*(2*l)-1) {p,q} := by
      rw [hr]
      exact (free_iff_hits (by omega) _).mp (hdec.symm ▸ hf)
    obtain ⟨hpk, hkq, hgap, hodd⟩ :=
      (pair_hits_iff (by omega) hp (by omega) hpq).mp hh
    let x := 2*l-p
    let y := q-2*l
    have hxy : x+y ≤ 2*l := by dsimp [x,y]; omega
    have hflags : x%2=1 ∨ y%2=1 := by dsimp [x,y]; omega
    have hy : y/2 ≤ l := by omega
    have hsum : x/2+y/2 < l := by omega
    refine ⟨((x/2,l-y/2),(x%2,y%2)), mem_domain.mpr ⟨by omega, by omega, by omega,
      by omega, hflags⟩, ?_⟩
    have hpair : pair l ((x/2,l-y/2),(x%2,y%2)) = (p,q) := by
      have hx : x = 2*l-p := rfl
      have hy' : y = q-2*l := rfl
      apply Prod.ext <;> dsimp [pair] <;> omega
    simpa only [decode, hpair] using hdec
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hp, hpq, hq, hpk, hkq, hgap, hodd⟩ := pair_bounds hz
    let p := (pair l z).1
    let q := (pair l z).2
    change p < q at hpq
    have hH : ({p,q} : Finset ℕ) ⊆ window l := holes_subset hp hpq.le hq
    have hcard : ({p,q} : Finset ℕ).card = 2 := by simp [hpq.ne]
    have hit : Hits (2*l) (4*l-1) {p,q} := by
      rw [← hr]
      have hq' : q ≤ 2*(2*l)-1 := by rw [hr]; exact hq
      exact (pair_hits_iff (k := 2*l) (by omega) hp hq' hpq.le).mpr ⟨hpk,hkq,hgap,hodd⟩
    refine ⟨sdiff_subset, ?_, (free_iff_hits (k := 2*l) (by omega) _).mpr hit⟩
    change (window l \ {p,q}).card = 4*l-3
    rw [card_sdiff_of_subset hH, card_window, hcard]
    omega

/-- For k=2l there are exactly 3*choose(l+1,2) extremizers at N=4l-1. -/
theorem card_extremalSets (l : ℕ) (hl : 0 < l) :
    (extremalSets l).card = 3 * (l+1).choose 2 := by
  rw [extremal_eq_image l hl, card_image_of_injOn (decode_injective l)]
  have ht : (triangle l).card = (l+1).choose 2 := by
    have h := card_product_filter_lt (s := range (l+1))
    simpa [triangle] using h
  have hf : flags.card = 3 := by decide
  exact (card_product _ _).trans (by rw [ht, hf, Nat.mul_comm])

#print axioms pair_hits_iff
#print axioms maxCard_first_two_holes
#print axioms card_extremalSets

end Erdos142FirstTwoHoles
