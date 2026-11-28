import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three-point cyclic hitting sets

Formalization of the classification in Left to Solve note #191605 by @dwilfand-sys,
which credits user1673563, Math Stack Exchange question 5088408, for the
odd-modulus doubling argument. The even-modulus lemmas use a unit that
flips odd sites and show how to descend on the subgroup of even residues.
-/

namespace Erdos142OddSemicircle

/-- Every progression of the given length with invertible step meets H. -/
def Hits (N length : ℕ) (H : Set (ZMod N)) : Prop :=
  ∀ (u : (ZMod N)ˣ) (a : ZMod N), ∃ i : ℕ, i < length ∧
    a + (i : ZMod N) * (u : ZMod N) ∈ H

/-- Specialize the hitting property to progressions of length floor(N/2). -/
def HitsHalf (N : ℕ) (H : Set (ZMod N)) : Prop :=
  Hits N (N / 2) H

private lemma hits_affine {N : ℕ} {H : Set (ZMod N)}
    (hH : HitsHalf N H) (v : (ZMod N)ˣ) (b : ZMod N) :
    HitsHalf N ((fun x : ZMod N => (v : ZMod N) * x + b) '' H) := by
  intro u a
  obtain ⟨i, hi, h⟩ := hH (v⁻¹ * u) ((↑(v⁻¹) : ZMod N) * (a - b))
  refine ⟨i, hi, _, h, ?_⟩
  change (v : ZMod N) * ((↑(v⁻¹) : ZMod N) * (a - b) +
      (i : ZMod N) * ((↑(v⁻¹) : ZMod N) * (u : ZMod N))) + b = _
  calc
    _ = ((v : ZMod N) * (↑(v⁻¹) : ZMod N)) *
        (a - b + (i : ZMod N) * (u : ZMod N)) + b := by ring
    _ = _ := by rw [v.mul_inv, one_mul]; ring

private lemma gap_le_half {N lo hi : ℕ} {H : Set (ZMod N)}
    (hH : HitsHalf N H) (empty : ∀ t : ℕ, lo < t → t < hi → (t : ZMod N) ∉ H) :
    hi - lo ≤ N / 2 := by
  by_contra! h
  obtain ⟨i, hi', hmem⟩ := hH 1 (↑(lo + 1) : ZMod N)
  apply empty (lo + 1 + i) (by omega) (by omega)
  simpa only [Nat.cast_add, Units.val_one, mul_one] using hmem

private def triple (N x y : ℕ) : Set (ZMod N) :=
  {0, (x : ZMod N), (↑(x + y) : ZMod N)}

private def valid (N x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = N ∧ HitsHalf N (triple N x y)

private lemma gap_bounds {N x y z : ℕ} (hOdd : Odd N) (h : valid N x y z) :
    2 * x < N ∧ 2 * y < N ∧ 2 * z < N := by
  obtain ⟨hx, hy, hz, hsum, hhit⟩ := h
  have oddN := Nat.odd_iff.mp hOdd
  have hN : 0 < N := by omega
  have cast_eq {t s : ℕ} (ht : t < N) (hs : s < N)
      (eq : (t : ZMod N) = (s : ZMod N)) : t = s := by
    have hmod := (ZMod.natCast_eq_natCast_iff' t s N).mp eq
    rwa [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hs] at hmod
  have exclude (t : ℕ) (ht : t < N) (h0 : t ≠ 0) (h1 : t ≠ x)
      (h2 : t ≠ x + y) : (t : ZMod N) ∉ triple N x y := by
    intro hm
    simp only [triple, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with hm | hm | hm
    · exact h0 (cast_eq ht hN (by simpa only [Nat.cast_zero] using hm))
    · exact h1 (cast_eq ht (by omega) hm)
    · exact h2 (cast_eq ht (by omega) hm)
  have bx := gap_le_half (lo := 0) (hi := x) hhit
    (fun t h0 htx => exclude t (by omega) (by omega) (by omega) (by omega))
  have by' := gap_le_half (lo := x) (hi := x+y) hhit
    (fun t htx htxy => exclude t (by omega) (by omega) (by omega) (by omega))
  have bz := gap_le_half (lo := x+y) (hi := N) hhit
    (fun t htxy htN => exclude t htN (by omega) (by omega) (by omega))
  omega

private lemma valid_double {N x y z : ℕ} (hOdd : Odd N) (h : valid N x y z) :
    valid N (N - 2*z) (N - 2*y) (N - 2*x) := by
  obtain ⟨bx, by', bz⟩ := gap_bounds hOdd h
  obtain ⟨_, _, _, hsum, hhit⟩ := h
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  let unit := ZMod.unitOfCoprime 2 hOdd.coprime_two_left
  have hu : (unit : ZMod N) = 2 := by
    simpa only [Nat.cast_ofNat] using ZMod.coe_unitOfCoprime 2 hOdd.coprime_two_left
  have h₁ : 2 * (x+y) = N + (N-2*z) := by omega
  have h₂ : 2*x = (N-2*z) + (N-2*y) := by omega
  have h₁' : (2 : ZMod N) * (↑(x+y) : ZMod N) = (↑(N-2*z) : ZMod N) := by
    calc
      _ = (↑(2*(x+y)) : ZMod N) := by rw [Nat.cast_mul, Nat.cast_ofNat]
      _ = _ := by rw [h₁, Nat.cast_add, ZMod.natCast_self, zero_add]
  have h₂' : (2 : ZMod N) * (x : ZMod N) =
      (↑((N-2*z)+(N-2*y)) : ZMod N) := by
    rw [← h₂, Nat.cast_mul, Nat.cast_ofNat]
  have himage : (fun t : ZMod N => (unit : ZMod N) * t + 0) '' triple N x y =
      triple N (N - 2*z) (N - 2*y) := by
    simp only [triple, Set.image_insert_eq, Set.image_singleton, hu, mul_zero, add_zero, h₁', h₂']
    exact congrArg (insert (0 : ZMod N)) (Set.pair_comm _ _)
  rw [← himage]
  exact hits_affine hhit unit 0

private def bounded (N B x y z : ℕ) : Prop :=
  (3*x ≤ N+B ∧ N ≤ 3*x+B) ∧
  (3*y ≤ N+B ∧ N ≤ 3*y+B) ∧
  (3*z ≤ N+B ∧ N ≤ 3*z+B)

/-- A uniform integer bound on the deviations improves by at least one
whenever positive, because the doubled gaps have twice the deviation. -/
private lemma rigid (N : ℕ) (hOdd : Odd N) :
    ∀ x y z : ℕ, valid N x y z → 3*x = N ∧ 3*y = N ∧ 3*z = N := by
  have shrink (B : ℕ) :
      (∀ x y z, valid N x y z → bounded N B x y z) →
      ∀ x y z, valid N x y z → 3*x = N ∧ 3*y = N ∧ 3*z = N := by
    induction B with
    | zero =>
      intro hb x y z h
      obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, hz, hz'⟩ := hb x y z h
      omega
    | succ B ih =>
      intro hb
      apply ih
      intro x y z h
      obtain ⟨bx, by', bz⟩ := gap_bounds hOdd h
      obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := hb _ _ _ (valid_double hOdd h)
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩
  apply shrink (2*N)
  intro x y z h
  obtain ⟨_, _, _, hsum, _⟩ := h
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by omega⟩

private lemma ordered_offsets {N : ℕ} [NeZero N] (hOdd : Odd N)
    {b c : ZMod N} (hb : b ≠ 0) (hbc : b.val < c.val)
    (hH : HitsHalf N {0,b,c}) :
    ∃ t : ℕ, 0 < t ∧ N = 3*t ∧ b = (t : ZMod N) ∧ c = (↑(2*t) : ZMod N) := by
  let x := b.val
  let y := c.val - b.val
  let z := N - c.val
  have hx : 0 < x := Nat.pos_of_ne_zero fun h => hb ((ZMod.val_eq_zero _).mp h)
  have hc := c.val_lt
  have hxy : x + y = c.val := by dsimp [x,y]; omega
  have hcast : triple N x y = {0,b,c} := by
    dsimp only [triple, x]
    have hxy' : b.val + y = c.val := hxy
    rw [hxy', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have h : valid N x y z := by
    refine ⟨hx, ?_, ?_, ?_, hcast.symm ▸ hH⟩
    · dsimp [y]; omega
    · dsimp [z]; omega
    · dsimp [z]; omega
  obtain ⟨h₁, h₂, _⟩ := rigid N hOdd x y z h
  have hc' : c.val = 2*x := by omega
  refine ⟨x, hx, h₁.symm, (ZMod.natCast_zmod_val b).symm, ?_⟩
  rw [← hc', ZMod.natCast_zmod_val]

/-- In odd modulus, three distinct sites meeting every unit-step progression
of length floor(N/2) form an equally spaced triple. -/
theorem odd_triple_equally_spaced {N : ℕ} (hOdd : Odd N) {a b c : ZMod N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hH : HitsHalf N {a,b,c}) :
    ∃ t : ℕ, 0 < t ∧ N = 3*t ∧
      ({a,b,c} : Set (ZMod N)) = {a, a + (t : ZMod N), a + (↑(2*t) : ZMod N)} := by
  have hN : N ≠ 0 := by
    intro hzero
    subst N
    exact (by decide : ¬ Odd (0 : ℕ)) hOdd
  let _ : NeZero N := ⟨hN⟩
  have himage : (fun x : ZMod N => (↑(1 : (ZMod N)ˣ) : ZMod N) * x + -a) ''
      ({a,b,c} : Set (ZMod N)) = {0,b-a,c-a} := by
    simp only [Set.image_insert_eq, Set.image_singleton, Units.val_one, one_mul,
      add_neg_cancel, sub_eq_add_neg]
  have hshift : HitsHalf N {0,b-a,c-a} := by
    rw [← himage]
    exact hits_affine hH 1 (-a)
  have hb : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hc : c-a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hv : (b-a).val ≠ (c-a).val := by
    intro h
    have he : b-a = c-a := ZMod.val_injective N h
    exact hbc (by simpa only [sub_add_cancel] using congrArg (fun x : ZMod N => x+a) he)
  rcases lt_or_gt_of_ne hv with hlt | hlt
  · obtain ⟨t, ht, hNt, hbt, hct⟩ := ordered_offsets hOdd hb hlt hshift
    have hb' : b = a + (t : ZMod N) := by rw [← hbt]; ring
    have hc' : c = a + (↑(2*t) : ZMod N) := by rw [← hct]; ring
    exact ⟨t, ht, hNt, by rw [← hb', ← hc']⟩
  · have hshift' : HitsHalf N {0,c-a,b-a} := by
      rw [← Set.pair_comm (b-a) (c-a)]
      exact hshift
    obtain ⟨t, ht, hNt, hct, hbt⟩ := ordered_offsets hOdd hc hlt hshift'
    have hc' : c = a + (t : ZMod N) := by rw [← hct]; ring
    have hb' : b = a + (↑(2*t) : ZMod N) := by rw [← hbt]; ring
    refine ⟨t, ht, hNt, ?_⟩
    rw [← hb', ← hc', Set.pair_comm b c]

/-- An equally spaced triple meets every invertible-step progression of
length N/3, for every positive modulus divisible by three. -/
theorem equally_spaced_hits (t : ℕ) (ht : 0 < t) (a : ZMod (3*t)) :
    Hits (3*t) t {a,a+(t : ZMod (3*t)),a+(↑(2*t) : ZMod (3*t))} := by
  let _ : NeZero t := ⟨ht.ne'⟩
  let _ : NeZero (3*t) := ⟨by omega⟩
  let π := ZMod.castHom (show t ∣ 3*t from dvd_mul_left t 3) (ZMod t)
  intro u c
  let v := Units.map π.toMonoidHom u
  let i := ((π a - π c) * (↑(v⁻¹) : ZMod t)).val
  have hi : i < t := ZMod.val_lt _
  let p := c + (i : ZMod (3*t)) * (u : ZMod (3*t)) - a
  have hz : π p = 0 := by
    dsimp only [p]
    rw [map_sub, map_add, map_mul, map_natCast]
    change π c + (i : ZMod t) * (v : ZMod t) - π a = 0
    have hi' : (i : ZMod t) = (π a - π c) * (↑(v⁻¹) : ZMod t) :=
      ZMod.natCast_zmod_val _
    rw [hi', mul_assoc, v.inv_mul, mul_one]
    ring
  have hval := congrArg π (ZMod.natCast_zmod_val p)
  rw [map_natCast, hz] at hval
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff p.val t).mp hval
  have hsmall : q < 3 := by
    have hp' := p.val_lt
    by_contra! h
    have hle := Nat.mul_le_mul_left t h
    omega
  have hrep : (↑(t*q) : ZMod (3*t)) = p := by
    rw [← hq, ZMod.natCast_zmod_val]
  have he : c + (i : ZMod (3*t)) * (u : ZMod (3*t)) = a + p := by
    dsimp only [p]
    ring
  refine ⟨i, hi, ?_⟩
  rw [he, ← hrep]
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
  · simp
  · simp
  · rw [Nat.mul_comm t 2]
    simp

/-- The hitting length for an equally spaced triple is exactly N/3. -/
theorem equally_spaced_hits_iff (t length : ℕ) (ht : 0 < t) (a : ZMod (3*t)) :
    Hits (3*t) length {a,a+(t : ZMod (3*t)),a+(↑(2*t) : ZMod (3*t))} ↔ t ≤ length := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨i, hi, hmem⟩ := h 1 (a + 1)
    have hpos : 0 < i+1 := by omega
    have hsmall : i+1 < t := by omega
    have he : a + 1 + (i : ZMod (3*t)) = a + (↑(i+1) : ZMod (3*t)) := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    simp only [Units.val_one, mul_one, he, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have hcast (j : ℕ) (hj : j < 3*t)
        (eq : (↑(i+1) : ZMod (3*t)) = (↑j : ZMod (3*t))) : i+1 = j := by
      have hmod := (ZMod.natCast_eq_natCast_iff' (i+1) j (3*t)).mp eq
      rwa [Nat.mod_eq_of_lt (by omega : i+1 < 3*t), Nat.mod_eq_of_lt hj] at hmod
    rcases hmem with hm | hm | hm
    · have eq : (↑(i+1) : ZMod (3*t)) = (↑(0 : ℕ) : ZMod (3*t)) := by
        apply add_left_cancel (a := a)
        simpa only [Nat.cast_zero, add_zero] using hm
      have := hcast 0 (by omega) eq
      omega
    · have := hcast t (by omega) (add_left_cancel hm)
      omega
    · have := hcast (2*t) (by omega) (add_left_cancel hm)
      omega
  · intro h u c
    obtain ⟨i, hi, hm⟩ := equally_spaced_hits t ht a u c
    exact ⟨i, hi.trans_le h, hm⟩

/-- The full odd-modulus classification as an equivalence. -/
theorem odd_triple_hits_iff {N : ℕ} (hOdd : Odd N) {a b c : ZMod N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HitsHalf N {a,b,c} ↔
      ∃ t : ℕ, 0 < t ∧ N = 3*t ∧
        ({a,b,c} : Set (ZMod N)) = {a, a + (t : ZMod N), a + (↑(2*t) : ZMod N)} := by
  refine ⟨odd_triple_equally_spaced hOdd hab hac hbc, ?_⟩
  rintro ⟨t, ht, eq, hSet⟩
  subst N
  rw [hSet]
  exact (equally_spaced_hits_iff t ((3*t)/2) ht a).mpr (by omega)

/-! ## Mixed parity when the modulus is divisible by four -/

private lemma half_mul_two (L : ℕ) : (L : ZMod (2*L)) * 2 = 0 := by
  calc
    _ = (↑(2*L) : ZMod (2*L)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact mul_comm _ _
    _ = 0 := ZMod.natCast_self _

private def halfFlip (L : ℕ) (hEven : Even L) : (ZMod (2*L))ˣ := by
  let half : ZMod (2*L) := L
  have h0 : half * 2 = 0 := half_mul_two L
  have hs : half * half = 0 := by
    obtain ⟨m, hm⟩ := hEven
    have hLm : L = 2*m := by omega
    have hcast : half = (2 : ZMod (2*L)) * (m : ZMod (2*L)) := by
      calc
        _ = (↑(2*m) : ZMod (2*L)) := congrArg (fun z : ℕ => (z : ZMod (2*L))) hLm
        _ = _ := by rw [Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = half * (2 * (m : ZMod (2*L))) := congrArg (half * ·) hcast
      _ = _ := by rw [← mul_assoc, h0, zero_mul]
  have he : (1+half) * (1+half) = 1 := by
    calc
      _ = 1 + half*2 + half*half := by ring
      _ = _ := by rw [h0, hs, add_zero, add_zero]
  exact ⟨1+half, 1+half, he, he⟩

private lemma half_mul_parity {L : ℕ} [NeZero (2*L)] (x : ZMod (2*L)) :
    (L : ZMod (2*L)) * x = (L : ZMod (2*L)) * (↑(x.val % 2) : ZMod (2*L)) := by
  have he : 2 * (x.val/2) + x.val%2 = x.val := by omega
  have hce : (↑(2 * (x.val/2) + x.val%2) : ZMod (2*L)) = x := by
    rw [he, ZMod.natCast_zmod_val]
  calc
    _ = (L : ZMod (2*L)) * (↑(2 * (x.val/2) + x.val%2) : ZMod (2*L)) :=
      congrArg ((L : ZMod (2*L)) * ·) hce.symm
    _ = _ := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, ← mul_assoc,
        half_mul_two, zero_mul, zero_add]

private lemma half_shift_val {L : ℕ} [NeZero (2*L)] (x : ZMod (2*L)) :
    (x+(L : ZMod (2*L))).val =
        if x.val < L then x.val+L else x.val-L := by
  have hv : x.val < 2*L := x.val_lt
  split_ifs with hx
  · have h : x+(L : ZMod (2*L)) = (↑(x.val+L) : ZMod (2*L)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [h, ZMod.val_natCast_of_lt (by omega)]
  · have he : x.val+L = 2*L+(x.val-L) := by omega
    have h : x+(L : ZMod (2*L)) = (↑(x.val-L) : ZMod (2*L)) := by
      calc
        _ = (↑(x.val+L) : ZMod (2*L)) := by rw [Nat.cast_add, ZMod.natCast_zmod_val]
        _ = _ := by rw [he, Nat.cast_add, ZMod.natCast_self, zero_add]
    rw [h, ZMod.val_natCast_of_lt (by omega)]

private lemma hit_opposite_halves {L : ℕ} [NeZero (2*L)] {b c : ZMod (2*L)}
    (h : HitsHalf (2*L) {0,b,c}) :
    (b.val < L → L ≤ c.val) ∧ (L < b.val → c.val ≤ L) := by
  have hL : 0 < L := by
    have hn := NeZero.ne (2*L)
    omega
  constructor
  · intro hb
    by_contra! hc
    obtain ⟨i, hi, hm⟩ := h 1 (L : ZMod (2*L))
    have hval : (↑(L+i) : ZMod (2*L)).val = L+i := ZMod.val_natCast_of_lt (by omega)
    have ht : (↑(L+i) : ZMod (2*L)) ∈ ({0,b,c} : Set (ZMod (2*L))) := by
      simpa only [Nat.cast_add, Units.val_one, mul_one] using hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with he | he | he
    · have hz := congrArg (fun x : ZMod (2*L) => x.val) he
      rw [hval, ZMod.val_zero] at hz
      omega
    · have hz := congrArg (fun x : ZMod (2*L) => x.val) he
      rw [hval] at hz
      omega
    · have hz := congrArg (fun x : ZMod (2*L) => x.val) he
      rw [hval] at hz
      omega
  · intro hb
    by_contra! hc
    obtain ⟨i, hi, hm⟩ := h 1 1
    have hval : (↑(1+i) : ZMod (2*L)).val = 1+i := ZMod.val_natCast_of_lt (by omega)
    have ht : (↑(1+i) : ZMod (2*L)) ∈ ({0,b,c} : Set (ZMod (2*L))) := by
      simpa only [Nat.cast_add, Nat.cast_one, Units.val_one, mul_one] using hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with he | he | he
    · have hz := congrArg (fun x : ZMod (2*L) => x.val) he
      rw [hval, ZMod.val_zero] at hz
      omega
    · have hz := congrArg (fun x : ZMod (2*L) => x.val) he
      rw [hval] at hz
      omega
    · have hz := congrArg (fun x : ZMod (2*L) => x.val) he
      rw [hval] at hz
      omega

/-- At a modulus divisible by four, a normalized hitting triple with just
one odd site must have its two even sites antipodal. -/
theorem even_half_mixed_forces_antipodes {L : ℕ} (hL : 0 < L) (hEven : Even L)
    {b c : ZMod (2*L)} (hb : b.val%2 = 0) (hc : c.val%2 = 1)
    (h : HitsHalf (2*L) {0,b,c}) :
    b = (L : ZMod (2*L)) := by
  let _ : NeZero (2*L) := ⟨by omega⟩
  let u := halfFlip L hEven
  have hu : (u : ZMod (2*L)) = 1 + (L : ZMod (2*L)) := rfl
  have hbe : (u : ZMod (2*L)) * b = b := by
    rw [hu, add_mul, one_mul, half_mul_parity, hb, Nat.cast_zero, mul_zero, add_zero]
  have hco : (u : ZMod (2*L)) * c = c + (L : ZMod (2*L)) := by
    rw [hu, add_mul, one_mul, half_mul_parity, hc, Nat.cast_one, mul_one]
  have heq : (fun t : ZMod (2*L) => (u : ZMod (2*L)) * t + 0) ''
      ({0,b,c} : Set (ZMod (2*L))) = {0,b,c+(L : ZMod (2*L))} := by
    simp only [Set.image_insert_eq, Set.image_singleton, mul_zero, add_zero, hbe, hco]
  have hflip : HitsHalf (2*L) {0,b,c+(L : ZMod (2*L))} := by
    rw [← heq]
    exact hits_affine h u 0
  have hob := hit_opposite_halves h
  have hfb := hit_opposite_halves hflip
  have hLmod := Nat.even_iff.mp hEven
  have hcn : c.val ≠ L := by omega
  have hcv := c.val_lt
  have hbval : b.val = L := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hb' | hb'
    · have hc' : L ≤ c.val := hob.1 hb'
      have ht := hfb.1 hb'
      rw [half_shift_val c, if_neg (by omega)] at ht
      omega
    · have hc' : c.val ≤ L := hob.2 hb'
      have ht := hfb.2 hb'
      rw [half_shift_val c, if_pos (by omega)] at ht
      omega
  exact ZMod.val_injective _ (hbval.trans (ZMod.val_natCast_of_lt (by omega)).symm)

private lemma sub_parity_eq_zero {L : ℕ} [NeZero (2*L)] (a b : ZMod (2*L)) :
    (b-a).val%2 = 0 ↔ b.val%2 = a.val%2 := by
  let π := ZMod.castHom (dvd_mul_right 2 L) (ZMod 2)
  have hval (x : ZMod (2*L)) : (π x).val = x.val%2 := by
    have hx : π x = (x.val : ZMod 2) :=
      (congrArg π (ZMod.natCast_zmod_val x).symm).trans (map_natCast π _)
    rw [hx, ZMod.val_natCast]
  calc
    _ ↔ (π (b-a)).val = 0 := by rw [hval]
    _ ↔ π (b-a) = 0 := ZMod.val_eq_zero _
    _ ↔ π b = π a := by rw [map_sub, sub_eq_zero]
    _ ↔ _ := by
      rw [← hval b, ← hval a]
      exact ⟨congrArg ZMod.val, fun eq => ZMod.val_injective 2 eq⟩

private lemma mixed_pivot {L : ℕ} (hL : 0 < L) (hEven : Even L)
    {a b c : ZMod (2*L)} (hab : b.val%2 = a.val%2) (hac : c.val%2 ≠ a.val%2)
    (h : HitsHalf (2*L) {a,b,c}) : b = a + (L : ZMod (2*L)) := by
  let _ : NeZero (2*L) := ⟨by omega⟩
  have hshift : HitsHalf (2*L) {0,b-a,c-a} := by
    simpa only [Set.image_insert_eq, Set.image_singleton, Units.val_one, one_mul,
      add_neg_cancel, sub_eq_add_neg] using hits_affine h 1 (-a)
  have hbe := (sub_parity_eq_zero a b).mpr hab
  have hco : (c-a).val%2 = 1 := by
    have hn : (c-a).val%2 ≠ 0 := fun h => hac ((sub_parity_eq_zero a c).mp h)
    omega
  have hb := even_half_mixed_forces_antipodes hL hEven hbe hco hshift
  rw [← hb]
  ring

/-- A half-length hitting triple modulo a multiple of four either has
uniform parity or has an antipodal pair. -/
theorem uniform_parity_or_antipodes {L : ℕ} (hL : 0 < L) (hEven : Even L)
    {a b c : ZMod (2*L)} (h : HitsHalf (2*L) {a,b,c}) :
    (b.val%2 = a.val%2 ∧ c.val%2 = a.val%2) ∨
      b = a + (L : ZMod (2*L)) ∨ c = a + (L : ZMod (2*L)) ∨ c = b + (L : ZMod (2*L)) := by
  by_cases hab : b.val%2 = a.val%2
  · by_cases hac : c.val%2 = a.val%2
    · exact Or.inl ⟨hab, hac⟩
    · exact Or.inr (Or.inl (mixed_pivot hL hEven hab hac h))
  · by_cases hac : c.val%2 = a.val%2
    · have hs : HitsHalf (2*L) {a,c,b} := by rwa [Set.pair_comm c b]
      exact Or.inr (Or.inr (Or.inl (mixed_pivot hL hEven hac hab hs)))
    · have hbc : c.val%2 = b.val%2 := by omega
      have hs : HitsHalf (2*L) {b,c,a} := by
        have he : ({b,c,a} : Set (ZMod (2*L))) = {a,b,c} := by
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_left_comm, or_comm]
        rwa [he]
      exact Or.inr (Or.inr (Or.inr (mixed_pivot hL hEven hbc (Ne.symm hab) hs)))

/-! ## Passing to the subgroup of even residues -/

/-- The homomorphism identifying ZMod L with the even residues of ZMod (2*L). -/
def doubleEmbed (L : ℕ) : ZMod L →+ ZMod (2*L) :=
  ZMod.lift L ⟨zmultiplesHom _ (2 : ZMod (2*L)), by
    change (L : ℤ) • (2 : ZMod (2*L)) = 0
    rw [zsmul_eq_mul, Int.cast_natCast, half_mul_two]⟩

private lemma doubleEmbed_intCast (L : ℕ) (x : ℤ) :
    doubleEmbed L (x : ZMod L) = (x : ZMod (2*L)) * 2 := by
  simp [doubleEmbed, zsmul_eq_mul]

private lemma doubleEmbed_natCast (L x : ℕ) :
    doubleEmbed L (x : ZMod L) = (x : ZMod (2*L)) * 2 := by
  simpa only [Int.cast_natCast] using doubleEmbed_intCast L (x : ℤ)

private lemma doubleEmbed_injective (L : ℕ) : Function.Injective (doubleEmbed L) := by
  apply (ZMod.lift_injective (n := L)).mpr
  intro x hx
  change x • (2 : ZMod (2*L)) = 0 at hx
  have hz : (↑(2*x) : ZMod (2*L)) = 0 := by
    calc
      _ = (2 : ZMod (2*L)) * (x : ZMod (2*L)) := by rw [Int.cast_mul, Int.cast_ofNat]
      _ = (x : ZMod (2*L)) * (2 : ZMod (2*L)) := mul_comm _ _
      _ = 0 := by rwa [zsmul_eq_mul] at hx
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*x) (2*L)).mp hz
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)] at hd
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x L).mpr hd

private lemma lift_unit_repr {L : ℕ} [NeZero L] (u : (ZMod L)ˣ) :
    ∃ r : ℕ, Odd r ∧ r.Coprime (2*L) ∧ (r : ZMod L) = (u : ZMod L) := by
  let r := (u : ZMod L).val
  have hr : (r : ZMod L) = (u : ZMod L) := ZMod.natCast_zmod_val _
  have hrC : r.Coprime L := (ZMod.isUnit_iff_coprime r L).mp (hr.symm ▸ u.isUnit)
  by_cases hOdd : Odd r
  · exact ⟨r, hOdd, Nat.Coprime.mul_right (Nat.coprime_two_right.mpr hOdd) hrC, hr⟩
  · have hrmod : r%2 ≠ 1 := fun hh => hOdd (Nat.odd_iff.mpr hh)
    have hrD : 2 ∣ r := ⟨r/2, by omega⟩
    have hLmod : L%2 = 1 := Nat.odd_iff.mp (hrC.coprime_dvd_left hrD).odd_of_left
    have hOdd' : Odd (r+L) := Nat.odd_iff.mpr (by omega)
    refine ⟨r+L, hOdd', Nat.Coprime.mul_right (Nat.coprime_two_right.mpr hOdd')
      (Nat.coprime_add_self_left.mpr hrC), ?_⟩
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, hr]

/-- If the lifted set of even residues hits all half-length progressions,
the original set does too. Choose the lifted start to be odd so that
exactly the odd indices of the long progression can meet the lifted set. -/
theorem hits_half_descends {L : ℕ} (hL : 0 < L) {A : Set (ZMod L)}
    (h : HitsHalf (2*L) ((doubleEmbed L) '' A)) : HitsHalf L A := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let _ : NeZero (2*L) := ⟨by omega⟩
  intro u a
  obtain ⟨r, hrOdd, hrC, hr⟩ := lift_unit_repr u
  obtain ⟨j, hj, y, hy, he⟩ :=
    h (ZMod.unitOfCoprime r hrC) (doubleEmbed L a - (r : ZMod (2*L)))
  rw [ZMod.coe_unitOfCoprime] at he
  let π := ZMod.castHom (dvd_mul_right 2 L) (ZMod 2)
  have hπtwo : π (2 : ZMod (2*L)) = 0 :=
    (map_natCast π 2).trans (ZMod.natCast_self 2)
  have hπembed (x : ZMod L) : π (doubleEmbed L x) = 0 := by
    have hd : doubleEmbed L x = (x.val : ZMod (2*L)) * 2 :=
      (congrArg (doubleEmbed L) (ZMod.natCast_zmod_val x).symm).trans
        (doubleEmbed_natCast L x.val)
    rw [hd, map_mul, hπtwo, mul_zero]
  have hπr : π (r : ZMod (2*L)) = 1 := by
    rw [map_natCast]
    exact (ZMod.natCast_eq_natCast_iff' r 1 2).mpr (Nat.odd_iff.mp hrOdd)
  have hπe := congrArg π he
  rw [hπembed, map_add, map_sub, hπembed, map_mul, hπr, map_natCast, mul_one, zero_sub] at hπe
  have hj1 : (j : ZMod 2) = 1 := by
    calc
      _ = 1 + (-1 + (j : ZMod 2)) := by ring
      _ = _ := by rw [← hπe, add_zero]
  have hjOdd : j%2 = 1 := (ZMod.natCast_eq_natCast_iff' j 1 2).mp hj1
  let i := j/2
  have hji : j = 2*i+1 := by dsimp [i]; omega
  have hi : i < L/2 := by dsimp [i]; omega
  have hmap : doubleEmbed L (a + (i : ZMod L) * (u : ZMod L)) =
      doubleEmbed L a + ((2*i : ℕ) : ZMod (2*L)) * (r : ZMod (2*L)) := by
    rw [← hr, map_add, ← Nat.cast_mul, doubleEmbed_natCast, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hsame : doubleEmbed L y = doubleEmbed L (a + (i : ZMod L) * (u : ZMod L)) := by
    rw [hmap]
    calc
      _ = doubleEmbed L a - (r : ZMod (2*L)) + (j : ZMod (2*L)) * (r : ZMod (2*L)) := he
      _ = _ := by rw [hji, Nat.cast_add, Nat.cast_one]; ring
  exact ⟨i, hi, (doubleEmbed_injective L hsame) ▸ hy⟩

/-! ## Mixed parity when the half modulus is odd -/

private lemma half_add_half (L : ℕ) : (L : ZMod (2*L)) + (L : ZMod (2*L)) = 0 := by
  calc
    _ = (L : ZMod (2*L)) * 2 := by ring
    _ = _ := half_mul_two L

private lemma doubleEmbed_val {L : ℕ} [NeZero L] [NeZero (2*L)] (x : ZMod L) :
    (doubleEmbed L x).val = 2*x.val := by
  have h : doubleEmbed L x = (↑(2*x.val) : ZMod (2*L)) := by
    calc
      _ = doubleEmbed L (x.val : ZMod L) := congrArg (doubleEmbed L) (ZMod.natCast_zmod_val x).symm
      _ = (x.val : ZMod (2*L)) * 2 := doubleEmbed_natCast L x.val
      _ = _ := by rw [Nat.cast_mul, Nat.cast_ofNat]; exact mul_comm _ _
  have hx := x.val_lt
  rw [h, ZMod.val_natCast_of_lt (by omega)]

private lemma even_in_doubleEmbed {L : ℕ} [NeZero (2*L)] {x : ZMod (2*L)}
    (h : x.val%2 = 0) : ∃ y : ZMod L, doubleEmbed L y = x := by
  refine ⟨(↑(x.val/2) : ZMod L), ?_⟩
  calc
    _ = (↑(x.val/2) : ZMod (2*L)) * 2 := doubleEmbed_natCast L _
    _ = (↑((x.val/2)*2) : ZMod (2*L)) := by rw [Nat.cast_mul, Nat.cast_ofNat]
    _ = x := by rw [show (x.val/2)*2=x.val by omega, ZMod.natCast_zmod_val]

private lemma gap_between_le_half {L : ℕ} [NeZero (2*L)] {b c : ZMod (2*L)}
    (h : HitsHalf (2*L) {0,b,c}) : c.val - b.val ≤ L := by
  have hh := gap_le_half (lo := b.val) (hi := c.val) h
  suffices hgap : ∀ t : ℕ, b.val < t → t < c.val → (t : ZMod (2*L)) ∉ ({0,b,c} : Set _) by
    have := hh hgap
    omega
  intro t hb hc ht
  have hN := c.val_lt
  have hj : (t : ZMod (2*L)).val = t := ZMod.val_natCast_of_lt (by omega)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with ht | ht | ht
  · have he := congrArg (fun x : ZMod (2*L) => x.val) ht
    rw [hj, ZMod.val_zero] at he
    omega
  · have he := congrArg (fun x : ZMod (2*L) => x.val) ht
    rw [hj] at he
    omega
  · have he := congrArg (fun x : ZMod (2*L) => x.val) ht
    rw [hj] at he
    omega

private def mixed (L : ℕ) (B C : ZMod L) : Prop :=
  HitsHalf (2*L) {0, doubleEmbed L B, doubleEmbed L C + (L : ZMod (2*L))}

private lemma mixed_order {L : ℕ} [NeZero L] [NeZero (2*L)] {B C : ZMod L}
    (hC : C ≠ 0) (h : mixed L B C) :
    (2*B.val < L → C.val ≤ B.val) ∧ (L < 2*B.val → B.val ≤ C.val) := by
  let b := doubleEmbed L B
  let c := doubleEmbed L C + (L : ZMod (2*L))
  have hH : HitsHalf (2*L) {0,b,c} := h
  have hb : b.val = 2*B.val := doubleEmbed_val B
  have hc : c.val = if 2*C.val < L then 2*C.val+L else 2*C.val-L := by
    dsimp only [c]
    rw [half_shift_val, doubleEmbed_val]
  have hcv := C.val_lt
  have hcpos : 0 < C.val := Nat.pos_of_ne_zero (fun he => hC ((ZMod.val_eq_zero _).mp he))
  constructor
  · intro hB
    have hc' := (hit_opposite_halves hH).1 (show b.val < L by omega)
    have hgap := gap_between_le_half hH
    by_cases hh : 2*C.val < L
    · rw [if_pos hh] at hc
      omega
    · rw [if_neg hh] at hc
      omega
  · intro hB
    have hc' := (hit_opposite_halves hH).2 (show L < b.val by omega)
    have hH' : HitsHalf (2*L) {0,c,b} := by rwa [Set.pair_comm c b]
    have hgap := gap_between_le_half hH'
    by_cases hh : 2*C.val < L
    · rw [if_pos hh] at hc
      omega
    · rw [if_neg hh] at hc
      omega

private lemma odd_mul_half {L r : ℕ} (hr : Odd r) :
    (r : ZMod (2*L)) * (L : ZMod (2*L)) = (L : ZMod (2*L)) := by
  obtain ⟨t, ht⟩ := hr
  have h : r=2*t+1 := by omega
  rw [h, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_mul, one_mul]
  have hz : (2 : ZMod (2*L)) * (t : ZMod (2*L)) * (L : ZMod (2*L)) = 0 := by
    calc
      _ = (t : ZMod (2*L)) * ((L : ZMod (2*L)) * 2) := by ring
      _ = _ := by rw [half_mul_two, mul_zero]
  rw [hz, zero_add]

private lemma mixed_double {L : ℕ} [NeZero L] (hOdd : Odd L) {B C : ZMod L}
    (h : mixed L B C) : mixed L (2*B) (2*C) := by
  have hodd' : Odd (L+2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hOdd; omega)
  have hcopL : (L+2).Coprime L := by
    rw [Nat.add_comm L 2, Nat.coprime_add_self_left]
    exact hOdd.coprime_two_left
  let u := ZMod.unitOfCoprime (L+2) (Nat.Coprime.mul_right hodd'.coprime_two_right hcopL)
  have hu : (u : ZMod (2*L)) = (↑(L+2) : ZMod (2*L)) := ZMod.coe_unitOfCoprime _ _
  have hmul (x : ZMod L) : (u : ZMod (2*L)) * doubleEmbed L x = doubleEmbed L (2*x) := by
    have hx : doubleEmbed L x = ((x.val : ℕ) : ZMod (2*L)) * 2 :=
      (congrArg (doubleEmbed L) (ZMod.natCast_zmod_val x).symm).trans (doubleEmbed_natCast L _)
    have hz : (L : ZMod (2*L)) * doubleEmbed L x = 0 := by
      rw [hx]
      calc
        _ = (x.val : ZMod (2*L)) * ((L : ZMod (2*L))*2) := by ring
        _ = _ := by rw [half_mul_two, mul_zero]
    calc
      _ = 2 * doubleEmbed L x := by rw [hu, Nat.cast_add, Nat.cast_ofNat, add_mul, hz, zero_add]
      _ = doubleEmbed L x + doubleEmbed L x := two_mul _
      _ = doubleEmbed L (x+x) := (map_add _ _ _).symm
      _ = _ := congrArg (doubleEmbed L) (two_mul x).symm
  have huC : (u : ZMod (2*L)) * (doubleEmbed L C + (L : ZMod (2*L))) =
      doubleEmbed L (2*C) + (L : ZMod (2*L)) := by
    rw [mul_add, hmul, hu, odd_mul_half hodd']
  change HitsHalf (2*L) {0, doubleEmbed L (2*B), doubleEmbed L (2*C) + (L : ZMod (2*L))}
  simpa only [Set.image_insert_eq, Set.image_singleton, add_zero, mul_zero, hmul, huC] using
    hits_affine h u 0

private lemma mixed_neg {L : ℕ} {B C : ZMod L} (h : mixed L B C) : mixed L (-B) (-C) := by
  have hh : -(L : ZMod (2*L)) = (L : ZMod (2*L)) := neg_eq_iff_add_eq_zero.mpr (half_add_half L)
  change HitsHalf (2*L) {0, doubleEmbed L (-B), doubleEmbed L (-C) + (L : ZMod (2*L))}
  simpa only [Set.image_insert_eq, Set.image_singleton, Units.coe_neg_one, add_zero,
    neg_one_mul, neg_zero, neg_add, hh, map_neg] using hits_affine h (-1) 0

private lemma mixed_impossible {L : ℕ} [NeZero L] [NeZero (2*L)] (hOdd : Odd L)
    {B C : ZMod L} (hB : B ≠ 0) (hC : C ≠ 0) (hBC : B ≠ C) (h : mixed L B C) : False := by
  have hOddMod := Nat.odd_iff.mp hOdd
  have hunit : IsUnit (2 : ZMod L) :=
    (ZMod.isUnit_iff_coprime 2 L).mpr hOdd.coprime_two_left
  have bound (n : ℕ) :
      ∀ b c : ZMod L, b ≠ 0 → c ≠ 0 → b ≠ c → mixed L b c →
      2*b.val < L → b.val+n < L := by
    induction n with
    | zero =>
      intro b c hb hc hbc hm hlo
      omega
    | succ n ih =>
      intro b c hb hc hbc hm hlo
      have hcb := (mixed_order hc hm).1 hlo
      have hcb' : c.val < b.val := by
        have hne : c.val ≠ b.val := fun he => hbc (ZMod.val_injective L he.symm)
        omega
      have hcblo : c.val+c.val < L := by omega
      have hdb : (2*b).val = 2*b.val := by
        rw [two_mul, ZMod.val_add_of_lt (by omega)]
        omega
      have hdc : (2*c).val = 2*c.val := by
        rw [two_mul, ZMod.val_add_of_lt hcblo]
        omega
      have hb2 : 2*b ≠ 0 := by
        intro he
        exact hb (hunit.mul_right_injective (by simpa only [mul_zero] using he))
      have hc2 : 2*c ≠ 0 := by
        intro he
        exact hc (hunit.mul_right_injective (by simpa only [mul_zero] using he))
      have hbc2 : 2*b ≠ 2*c := fun he => hbc (hunit.mul_right_injective he)
      have hm2 := mixed_double hOdd hm
      have hlo2 : 2*(2*b).val < L := by
        by_contra! hnot
        have hhigh : L < 2*(2*b).val := by omega
        have hrev := (mixed_order hc2 hm2).2 hhigh
        omega
      have hrec := ih (2*b) (2*c) hb2 hc2 hbc2 hm2 hlo2
      have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun he => hb ((ZMod.val_eq_zero _).mp he)
      omega
  by_cases hlo : 2*B.val < L
  · have := bound L B C hB hC hBC h hlo
    omega
  · have hBval := B.val_lt
    have hnegval : (-B).val = L-B.val := by rw [ZMod.neg_val, if_neg hB]
    have hB' : -B ≠ 0 := neg_ne_zero.mpr hB
    have hC' : -C ≠ 0 := neg_ne_zero.mpr hC
    have hBC' : -B ≠ -C := fun he => hBC (neg_injective he)
    have := bound L (-B) (-C) hB' hC' hBC' (mixed_neg h) (by omega)
    omega

/-- If the half modulus is odd, a normalized mixed-parity hitting triple
with two distinct even sites must have its odd site antipodal to one of them. -/
theorem odd_half_mixed_forces_antipodes {L : ℕ} (hOdd : Odd L)
    {b c : ZMod (2*L)} (hb0 : b ≠ 0) (hb : b.val%2 = 0) (hc : c.val%2 = 1)
    (h : HitsHalf (2*L) {0,b,c}) :
    c = (L : ZMod (2*L)) ∨ c = b + (L : ZMod (2*L)) := by
  have hOddMod := Nat.odd_iff.mp hOdd
  let _ : NeZero L := ⟨by omega⟩
  let _ : NeZero (2*L) := ⟨by omega⟩
  have hadj : (c+(L : ZMod (2*L))).val%2 = 0 := by
    rw [half_shift_val]
    split_ifs <;> omega
  obtain ⟨B, hB⟩ := even_in_doubleEmbed hb
  obtain ⟨C, hC⟩ := even_in_doubleEmbed hadj
  have hc' : c = doubleEmbed L C + (L : ZMod (2*L)) := by
    rw [hC, add_assoc, half_add_half, add_zero]
  by_contra! hn
  have hB0 : B ≠ 0 := by
    intro he
    apply hb0
    rw [← hB, he, map_zero]
  have hC0 : C ≠ 0 := by
    intro he
    apply hn.1
    rw [hc', he, map_zero, zero_add]
  have hBC : B ≠ C := by
    intro he
    apply hn.2
    rw [hc', ← he, hB]
  have hm : mixed L B C := by
    change HitsHalf (2*L) {0, doubleEmbed L B, doubleEmbed L C + (L : ZMod (2*L))}
    rwa [hB, ← hc']
  exact mixed_impossible hOdd hB0 hC0 hBC hm

private lemma mixed_pivot_general {L : ℕ} (hL : 0 < L)
    {a b c : ZMod (2*L)} (hba : b ≠ a) (hab : b.val%2 = a.val%2)
    (hac : c.val%2 ≠ a.val%2) (h : HitsHalf (2*L) {a,b,c}) :
    b = a + (L : ZMod (2*L)) ∨ c = a + (L : ZMod (2*L)) ∨ c = b + (L : ZMod (2*L)) := by
  rcases Nat.even_or_odd L with hEven | hOdd
  · exact Or.inl (mixed_pivot hL hEven hab hac h)
  · let _ : NeZero (2*L) := ⟨by omega⟩
    have hshift : HitsHalf (2*L) {0,b-a,c-a} := by
      simpa only [Set.image_insert_eq, Set.image_singleton, Units.val_one, one_mul,
        add_neg_cancel, sub_eq_add_neg] using hits_affine h 1 (-a)
    have hbe := (sub_parity_eq_zero a b).mpr hab
    have hco : (c-a).val%2 = 1 := by
      have hn : (c-a).val%2 ≠ 0 := fun he => hac ((sub_parity_eq_zero a c).mp he)
      omega
    rcases odd_half_mixed_forces_antipodes hOdd (sub_ne_zero.mpr hba) hbe hco hshift with he | he
    · refine Or.inr (Or.inl ?_)
      calc
        c = (c-a)+a := by ring
        _ = a + (L : ZMod (2*L)) := by rw [he]; ring
    · refine Or.inr (Or.inr ?_)
      calc
        c = (c-a)+a := by ring
        _ = b + (L : ZMod (2*L)) := by rw [he]; ring

private lemma not_opposite_symm {L : ℕ} {a b : ZMod (2*L)}
    (h : b ≠ a + (L : ZMod (2*L))) : a ≠ b + (L : ZMod (2*L)) := by
  intro he
  apply h
  rw [he, add_assoc, half_add_half, add_zero]

private lemma parity_of_no_antipodes {L : ℕ} (hL : 0 < L) {a b c : ZMod (2*L)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : HitsHalf (2*L) {a,b,c})
    (hB : b ≠ a + (L : ZMod (2*L))) (hC : c ≠ a + (L : ZMod (2*L)))
    (hBC : c ≠ b + (L : ZMod (2*L))) :
    b.val%2 = a.val%2 ∧ c.val%2 = a.val%2 := by
  by_cases hb : b.val%2 = a.val%2
  · refine ⟨hb, ?_⟩
    by_contra hc
    rcases mixed_pivot_general hL hab.symm hb hc h with he | he | he
    · exact hB he
    · exact hC he
    · exact hBC he
  · exfalso
    by_cases hc : c.val%2 = a.val%2
    · have hs : HitsHalf (2*L) {a,c,b} := by rwa [Set.pair_comm c b]
      rcases mixed_pivot_general hL hac.symm hc hb hs with he | he | he
      · exact hC he
      · exact hB he
      · exact not_opposite_symm hBC he
    · have hcb : c.val%2 = b.val%2 := by omega
      have hs : HitsHalf (2*L) {b,c,a} := by
        have he : ({b,c,a} : Set (ZMod (2*L))) = {a,b,c} := by
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_left_comm, or_comm]
        rwa [he]
      rcases mixed_pivot_general hL hbc.symm hcb (Ne.symm hb) hs with he | he | he
      · exact hBC he
      · exact not_opposite_symm hB he
      · exact not_opposite_symm hC he

private lemma doubleEmbed_twice (L x : ℕ) :
    doubleEmbed L (x : ZMod L) = (↑(2*x) : ZMod (2*L)) := by
  calc
    _ = (x : ZMod (2*L)) * 2 := doubleEmbed_natCast L x
    _ = _ := by rw [Nat.cast_mul, Nat.cast_ofNat]; exact mul_comm _ _

private lemma normalized_eq_spaced (N : ℕ) :
    0 < N → ∀ (b c : ZMod N), b ≠ 0 → c ≠ 0 → b ≠ c → HitsHalf N {0,b,c} →
      (Even N → b ≠ (↑(N/2) : ZMod N) ∧ c ≠ (↑(N/2) : ZMod N) ∧
        c ≠ b + (↑(N/2) : ZMod N)) →
      ∃ t : ℕ, 0 < t ∧ N = 3*t ∧
        ({0,b,c} : Set (ZMod N)) = {0,(t : ZMod N),(↑(2*t) : ZMod N)} := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN b c hb hc hbc hHit hNo
    rcases Nat.even_or_odd N with hEven | hOdd
    · obtain ⟨L, hL'⟩ := hEven
      have hN' : N = 2*L := by omega
      clear hL'
      subst N
      have hL : 0 < L := by omega
      have hEven' : Even (2*L) := ⟨L, by omega⟩
      have hdiv : (2*L)/2=L := by omega
      obtain ⟨hB, hC, hBC⟩ := hNo hEven'
      rw [hdiv] at hB hC hBC
      let _ : NeZero (2*L) := ⟨by omega⟩
      let _ : NeZero L := ⟨by omega⟩
      have hParity := parity_of_no_antipodes hL hb.symm hc.symm hbc hHit
        (by simpa only [zero_add] using hB) (by simpa only [zero_add] using hC) hBC
      rw [ZMod.val_zero] at hParity
      obtain ⟨B, hLiftB⟩ := even_in_doubleEmbed hParity.1
      obtain ⟨C, hLiftC⟩ := even_in_doubleEmbed hParity.2
      have hB0 : B ≠ 0 := by
        intro he
        exact hb (hLiftB.symm.trans (by rw [he, map_zero]))
      have hC0 : C ≠ 0 := by
        intro he
        exact hc (hLiftC.symm.trans (by rw [he, map_zero]))
      have hBC0 : B ≠ C := by
        intro he
        exact hbc (hLiftB.symm.trans ((congrArg (doubleEmbed L) he).trans hLiftC))
      have hLift : HitsHalf (2*L) (doubleEmbed L '' ({0,B,C} : Set (ZMod L))) := by
        rwa [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, map_zero, hLiftB, hLiftC]
      have hSmall := hits_half_descends hL hLift
      have hSmallNo (hLEven : Even L) : B ≠ (↑(L/2) : ZMod L) ∧ C ≠ (↑(L/2) : ZMod L) ∧
          C ≠ B + (↑(L/2) : ZMod L) := by
        have hMod := Nat.even_iff.mp hLEven
        have hd : doubleEmbed L (↑(L/2) : ZMod L) = (L : ZMod (2*L)) := by
          rw [doubleEmbed_twice, show 2*(L/2)=L by omega]
        refine ⟨?_, ?_, ?_⟩
        · intro he
          apply hB
          rw [← hLiftB, he, hd]
        · intro he
          apply hC
          rw [← hLiftC, he, hd]
        · intro he
          apply hBC
          rw [← hLiftC, he, map_add, hLiftB, hd]
      obtain ⟨t, ht, hLt, hEq⟩ := ih L (by omega) hL B C hB0 hC0 hBC0 hSmall hSmallNo
      have hImage := congrArg (fun S : Set (ZMod L) => doubleEmbed L '' S) hEq
      refine ⟨2*t, by omega, by omega, ?_⟩
      simpa only [Set.image_insert_eq, Set.image_singleton, map_zero, hLiftB, hLiftC,
        doubleEmbed_twice] using hImage
    · simpa only [zero_add] using odd_triple_equally_spaced hOdd hb.symm hc.symm hbc hHit

private lemma antipodal_pair_hits (L : ℕ) (hL : 0 < L) (a : ZMod (2*L)) :
    HitsHalf (2*L) {a,a+(L : ZMod (2*L))} := by
  let _ : NeZero (2*L) := ⟨by omega⟩
  intro u c
  let p := (a-c) * (↑(u⁻¹) : ZMod (2*L))
  have hp : p.val < 2*L := p.val_lt
  have hstep : c + (p.val : ZMod (2*L)) * (u : ZMod (2*L)) = a := by
    rw [ZMod.natCast_zmod_val]
    dsimp only [p]
    rw [mul_assoc, u.inv_mul, mul_one]
    ring
  by_cases hlt : p.val < L
  · exact ⟨p.val, by omega, Set.mem_insert_iff.mpr (Or.inl hstep)⟩
  · have hu := ZMod.natCast_zmod_val (u : ZMod (2*L))
    have hc : (u : ZMod (2*L)).val.Coprime (2*L) :=
      (ZMod.isUnit_iff_coprime _ _).mp (hu.symm ▸ u.isUnit)
    have ho : Odd (u : ZMod (2*L)).val :=
      Nat.coprime_two_right.mp (hc.coprime_dvd_right (dvd_mul_right 2 L))
    have hmul : (L : ZMod (2*L)) * (u : ZMod (2*L)) = (L : ZMod (2*L)) := by
      calc
        _ = (u : ZMod (2*L)) * (L : ZMod (2*L)) := mul_comm _ _
        _ = ((u : ZMod (2*L)).val : ZMod (2*L)) * (L : ZMod (2*L)) :=
          congrArg (fun x : ZMod (2*L) => x * (L : ZMod (2*L))) hu.symm
        _ = _ := odd_mul_half ho
    let i := p.val-L
    have hi : (p.val : ZMod (2*L)) = (i : ZMod (2*L))+(L : ZMod (2*L)) := by
      rw [← Nat.cast_add, show i+L=p.val by dsimp [i]; omega]
    rw [hi, add_mul, hmul, ← add_assoc] at hstep
    have hlast : c + (i : ZMod (2*L)) * (u : ZMod (2*L)) = a + (L : ZMod (2*L)) := by
      calc
        _ = (c + (i : ZMod (2*L)) * (u : ZMod (2*L))) +
            ((L : ZMod (2*L)) + (L : ZMod (2*L))) := by rw [half_add_half, add_zero]
        _ = _ := by rw [← add_assoc, hstep]
    exact ⟨i, by dsimp [i]; omega, Set.mem_insert_iff.mpr (Or.inr hlast)⟩

private lemma hitsHalf_mono {N : ℕ} {S T : Set (ZMod N)} (h : HitsHalf N S) (hs : S ⊆ T) :
    HitsHalf N T := by
  intro u a
  obtain ⟨i, hi, hm⟩ := h u a
  exact ⟨i, hi, hs hm⟩

/-- A three-point set on a finite cyclic group meets every invertible-step
progression of half the modulus exactly when it is equally spaced or
the modulus is even and it contains an antipodal pair. -/
theorem triple_hits_iff {N : ℕ} (hN : 0 < N) {a b c : ZMod N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HitsHalf N {a,b,c} ↔
      (Even N ∧ (b = a + (↑(N/2) : ZMod N) ∨ c = a + (↑(N/2) : ZMod N) ∨
        c = b + (↑(N/2) : ZMod N))) ∨
      (∃ t : ℕ, 0 < t ∧ N = 3*t ∧
        ({a,b,c} : Set (ZMod N)) = {a,a+(t : ZMod N),a+(↑(2*t) : ZMod N)}) := by
  constructor
  · intro h
    by_cases hOpp : Even N ∧ (b = a + (↑(N/2) : ZMod N) ∨ c = a + (↑(N/2) : ZMod N) ∨
        c = b + (↑(N/2) : ZMod N))
    · exact Or.inl hOpp
    · right
      have hshift : HitsHalf N {0,b-a,c-a} := by
        simpa only [Set.image_insert_eq, Set.image_singleton, Units.val_one, one_mul,
          add_neg_cancel, sub_eq_add_neg] using hits_affine h 1 (-a)
      have hne : b-a ≠ c-a := by
        intro he
        exact hbc (by simpa only [sub_add_cancel] using congrArg (fun x : ZMod N => x+a) he)
      have hNo (hE : Even N) :
          b-a ≠ (↑(N/2) : ZMod N) ∧ c-a ≠ (↑(N/2) : ZMod N) ∧
          c-a ≠ b-a + (↑(N/2) : ZMod N) := by
        refine ⟨?_, ?_, ?_⟩
        · intro he
          apply hOpp ⟨hE, Or.inl ?_⟩
          calc
            b = (b-a)+a := by ring
            _ = _ := by rw [he]; ring
        · intro he
          apply hOpp ⟨hE, Or.inr (Or.inl ?_)⟩
          calc
            c = (c-a)+a := by ring
            _ = _ := by rw [he]; ring
        · intro he
          apply hOpp ⟨hE, Or.inr (Or.inr ?_)⟩
          calc
            c = (c-a)+a := by ring
            _ = _ := by rw [he]; ring
      obtain ⟨t, ht, he, hSet⟩ :=
        normalized_eq_spaced N hN _ _ (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm)
          hne hshift hNo
      have himage := congrArg (fun S : Set (ZMod N) => (fun x : ZMod N => x+a) '' S) hSet
      have ht1 : (t : ZMod N)+a = a+(t : ZMod N) := add_comm _ _
      have ht2 : (↑(2*t) : ZMod N)+a = a+(↑(2*t) : ZMod N) := add_comm _ _
      exact ⟨t, ht, he, by simpa only [Set.image_insert_eq, Set.image_singleton, zero_add,
        sub_add_cancel, ht1, ht2] using himage⟩
  · rintro (⟨hEven, hOpp⟩ | ⟨t, ht, hSize, hEq⟩)
    · obtain ⟨L, hSize⟩ := hEven
      have hSize' : N=2*L := by omega
      clear hSize
      subst N
      have hL : 0 < L := by omega
      rw [show (2*L)/2=L by omega] at hOpp
      rcases hOpp with hB | hC | hBC
      · apply hitsHalf_mono (antipodal_pair_hits L hL a)
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        exact hx.elim Or.inl (fun he => Or.inr (Or.inl (he.trans hB.symm)))
      · apply hitsHalf_mono (antipodal_pair_hits L hL a)
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        exact hx.elim Or.inl (fun he => Or.inr (Or.inr (he.trans hC.symm)))
      · apply hitsHalf_mono (antipodal_pair_hits L hL b)
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        exact Or.inr (hx.imp_right (fun he => he.trans hBC.symm))
    · subst N
      rw [hEq]
      exact (equally_spaced_hits_iff t ((3*t)/2) ht a).mpr (by omega)

/-! ## All progressions with distinct terms -/

/-- Require a hit for every step whose additive order is at least the length. -/
def HitsProper (N length : ℕ) (H : Set (ZMod N)) : Prop :=
  ∀ a d : ZMod N, length ≤ addOrderOf d →
    ∃ i : ℕ, i < length ∧ a + (i : ZMod N)*d ∈ H

/-- The additive-order criterion is equivalent to distinctness of the displayed terms. -/
theorem proper_iff_distinct {N : ℕ} [NeZero N] (length : ℕ) (a d : ZMod N) :
    length ≤ addOrderOf d ↔ Function.Injective
      (fun i : Fin length => a + (i.val : ZMod N)*d) := by
  constructor
  · intro h i j he
    apply Fin.ext
    have he' : (i.val : ZMod N)*d = (j.val : ZMod N)*d := add_left_cancel he
    simp only [← nsmul_eq_mul] at he'
    have hm := nsmul_eq_nsmul_iff_modEq.mp he'
    change i.val % addOrderOf d = j.val % addOrderOf d at hm
    rwa [Nat.mod_eq_of_lt (i.isLt.trans_le h), Nat.mod_eq_of_lt (j.isLt.trans_le h)] at hm
  · intro h
    by_contra! he
    let i : Fin length := ⟨addOrderOf d, he⟩
    let j : Fin length := ⟨0, (Nat.zero_le _).trans_lt he⟩
    have hij : a + (i.val : ZMod N)*d = a + (j.val : ZMod N)*d := by
      dsimp [i,j]
      simp only [← nsmul_eq_mul, addOrderOf_nsmul_eq_zero, zero_nsmul]
    have hz : addOrderOf d = 0 := congrArg Fin.val (h hij)
    exact (addOrderOf_pos d).ne' hz

private lemma step_order {N : ℕ} [NeZero N] (d : ZMod N) :
    addOrderOf d = N / N.gcd d.val := by
  simpa only [ZMod.natCast_zmod_val] using ZMod.addOrderOf_coe d.val (NeZero.ne N)

private lemma unit_step_order {N : ℕ} [NeZero N] {d : ZMod N} (hu : IsUnit d) :
    addOrderOf d = N := by
  have hco : d.val.Coprime N :=
    (ZMod.isUnit_iff_coprime d.val N).mp ((ZMod.natCast_zmod_val d).symm ▸ hu)
  rw [step_order, Nat.gcd_comm, hco.gcd_eq_one, Nat.div_one]

private lemma hitsProper_to_units {N length : ℕ} [NeZero N] {H : Set (ZMod N)}
    (h : HitsProper N length H) (hl : length ≤ N) : Hits N length H := by
  intro u a
  apply h a (u : ZMod N)
  rwa [unit_step_order u.isUnit]

private lemma half_step_gcd {N : ℕ} [NeZero N] (hN : 4 ≤ N) {d : ZMod N}
    (h : N/2 ≤ addOrderOf d) : N.gcd d.val = 1 ∨ N.gcd d.val = 2 := by
  let g := N.gcd d.val
  have hp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg : g ∣ N := Nat.gcd_dvd_left _ _
  have he : g * (N/g) = N := (Nat.mul_comm _ _).trans (Nat.div_mul_cancel hg)
  have h' : N/2 ≤ N/g := step_order d ▸ h
  have hb : g ≤ 2 := by
    by_contra! hn
    have := Nat.mul_le_mul (show 3 ≤ g by omega) h'
    omega
  have hf : g = 1 ∨ g = 2 := by omega
  exact hf

/-- For odd modulus, every half-length proper progression already has a
unit step, apart from singleton progressions at modulus three. -/
theorem hitsProper_odd_half_iff {N : ℕ} (hN : 3 ≤ N) (hOdd : Odd N)
    (H : Set (ZMod N)) : HitsProper N (N/2) H ↔ HitsHalf N H := by
  let _ : NeZero N := ⟨by omega⟩
  refine ⟨fun h => hitsProper_to_units h (by omega), ?_⟩
  intro h a d hd
  by_cases hthree : N=3
  · subst N
    obtain ⟨i, hi, hm⟩ := h 1 a
    have hzero : i=0 := by omega
    subst i
    exact ⟨0, by decide, by simpa only [Nat.cast_zero, zero_mul, add_zero] using hm⟩
  · have hg : N.gcd d.val = 1 := by
      rcases half_step_gcd (by omega : 4 ≤ N) hd with h | h
      · exact h
      · have hTwo : 2 ∣ N := h ▸ Nat.gcd_dvd_left N d.val
        have hOddMod := Nat.odd_iff.mp hOdd
        obtain ⟨t, ht⟩ := hTwo
        omega
    have hu : IsUnit d := by
      have hc : d.val.Coprime N := by rw [Nat.Coprime, Nat.gcd_comm, hg]
      rw [← ZMod.natCast_zmod_val d]
      exact (ZMod.isUnit_iff_coprime _ _).mpr hc
    obtain ⟨u, hu⟩ := hu
    rw [← hu]
    exact h u a

/-- The set contains at least one representative from each parity class. -/
def BothParities (L : ℕ) (H : Set (ZMod (2*L))) : Prop :=
  (∃ x ∈ H, x.val%2 = 0) ∧ (∃ x ∈ H, x.val%2 = 1)

private lemma add_nat_parity {L : ℕ} [NeZero (2*L)] (a : ZMod (2*L)) (d : ℕ) :
    (a + (d : ZMod (2*L))).val%2 = (a.val+d)%2 := by
  have hcast : a + (d : ZMod (2*L)) = (↑(a.val+d) : ZMod (2*L)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 L)]

private lemma add_even_preserves_parity {L : ℕ} [NeZero (2*L)] (a : ZMod (2*L))
    {d : ℕ} (hd : d%2 = 0) : (a + (d : ZMod (2*L))).val%2 = a.val%2 := by
  rw [add_nat_parity]
  omega

private lemma step_two_order {L : ℕ} (hL : 2 ≤ L) :
    addOrderOf (2 : ZMod (2*L)) = L := by
  let _ : NeZero (2*L) := ⟨by omega⟩
  have hlt : 2 < 2*L := by omega
  have hval : (2 : ZMod (2*L)).val = 2 := ZMod.val_natCast_of_lt hlt
  rw [step_order, hval, Nat.gcd_eq_right (dvd_mul_right 2 L)]
  omega

private lemma hits_step_two_meets_parities {L : ℕ} (hL : 2 ≤ L) {H : Set (ZMod (2*L))}
    (h : HitsProper (2*L) L H) : BothParities L H := by
  let _ : NeZero (2*L) := ⟨by omega⟩
  have hh (a : ZMod (2*L)) : ∃ x ∈ H, x.val%2 = a.val%2 := by
    obtain ⟨i, _, hi⟩ := h a 2 (step_two_order hL).ge
    have he : (i : ZMod (2*L))*2 = (↑(2*i) : ZMod (2*L)) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact mul_comm _ _
    rw [he] at hi
    exact ⟨_, hi, add_even_preserves_parity a (by omega)⟩
  refine ⟨?_, ?_⟩
  · simpa only [ZMod.val_zero, Nat.zero_mod] using hh 0
  · have hv : (1 : ZMod (2*L)).val = 1 := ZMod.val_one'' (by omega)
    have he := hh 1
    rw [hv] at he
    exact he

private lemma gcd_two_step_hits_of_parity {L : ℕ} (hL : 2 ≤ L) {d a b : ZMod (2*L)}
    (hg : (2*L).gcd d.val = 2) (hp : b.val%2 = a.val%2) :
    ∃ i : ℕ, i < L ∧ a + (i : ZMod (2*L))*d = b := by
  let _ : NeZero L := ⟨by omega⟩
  let _ : NeZero (2*L) := ⟨by omega⟩
  have hdvd : 2 ∣ d.val := by
    have he := Nat.gcd_dvd_right (2*L) d.val
    rwa [hg] at he
  obtain ⟨s, hs⟩ := hdvd
  have hsd : doubleEmbed L (s : ZMod L) = d := by
    rw [doubleEmbed_twice, ← hs, ZMod.natCast_zmod_val]
  have hsc : s.Coprime L := by
    rw [hs, Nat.gcd_mul_left] at hg
    rw [Nat.Coprime, Nat.gcd_comm]
    omega
  obtain ⟨z, hz⟩ := even_in_doubleEmbed ((sub_parity_eq_zero a b).mpr hp)
  let v := ZMod.unitOfCoprime s hsc
  let j := (z * (↑(v⁻¹) : ZMod L)).val
  have hj : j < L := ZMod.val_lt _
  have hsolve : (j : ZMod L)*(s : ZMod L) = z := by
    dsimp only [j]
    rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime s hsc]
    change z * (↑(v⁻¹) : ZMod L) * (v : ZMod L) = z
    rw [mul_assoc, v.inv_mul, mul_one]
  have hmap : doubleEmbed L ((j : ZMod L)*(s : ZMod L)) = (j : ZMod (2*L))*d := by
    rw [← nsmul_eq_mul, map_nsmul, hsd, nsmul_eq_mul]
  refine ⟨j, hj, ?_⟩
  rw [← hmap, hsolve, hz]
  ring

/-- At even modulus only two proper half-length progression types occur.
The nonunit ones are precisely the two parity classes. -/
theorem hitsProper_even_half_iff {L : ℕ} (hL : 2 ≤ L) (H : Set (ZMod (2*L))) :
    HitsProper (2*L) L H ↔ HitsHalf (2*L) H ∧ BothParities L H := by
  let _ : NeZero (2*L) := ⟨by omega⟩
  constructor
  · intro h
    have ht := hitsProper_to_units h (show L ≤ 2*L by omega)
    exact ⟨by simpa only [HitsHalf, show (2*L)/2=L by omega] using ht,
      hits_step_two_meets_parities hL h⟩
  · rintro ⟨hHit, hP⟩ a d hd
    have hd' : (2*L)/2 ≤ addOrderOf d := by omega
    rcases half_step_gcd (by omega : 4 ≤ 2*L) hd' with h | h
    · have hu : IsUnit d := by
        have hc : d.val.Coprime (2*L) := by rw [Nat.Coprime, Nat.gcd_comm, h]
        rw [← ZMod.natCast_zmod_val d]
        exact (ZMod.isUnit_iff_coprime _ _).mpr hc
      obtain ⟨u, hu⟩ := hu
      obtain ⟨i, hi, hm⟩ := hHit u a
      exact ⟨i, by omega, hu ▸ hm⟩
    · have hchoose : ∃ b ∈ H, b.val%2 = a.val%2 := by
        by_cases he : a.val%2=0
        · exact he.symm ▸ hP.1
        · have ho : a.val%2=1 := by omega
          exact ho.symm ▸ hP.2
      obtain ⟨b, hb, hp⟩ := hchoose
      obtain ⟨i, hi, he⟩ := gcd_two_step_hits_of_parity hL h hp
      exact ⟨i, hi, he.symm ▸ hb⟩

/-- With nonunit steps included, an even-modulus three-site hitting set
must contain an antipodal pair and meet both parity classes. -/
theorem even_triple_hitsProper_iff {L : ℕ} (hL : 2 ≤ L) {a b c : ZMod (2*L)}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HitsProper (2*L) L {a,b,c} ↔
      (b = a+(L : ZMod (2*L)) ∨ c = a+(L : ZMod (2*L)) ∨ c = b+(L : ZMod (2*L))) ∧
        BothParities L {a,b,c} := by
  let _ : NeZero (2*L) := ⟨by omega⟩
  have hEven : Even (2*L) := ⟨L, by omega⟩
  have hhalf : (2*L)/2=L := by omega
  rw [hitsProper_even_half_iff hL]
  constructor
  · rintro ⟨hHit, hP⟩
    have ht := (triple_hits_iff (by omega : 0 < 2*L) hab hac hbc).mp hHit
    rw [hhalf] at ht
    rcases ht with ⟨_, h⟩ | ⟨t, _, hNt, hSet⟩
    · exact ⟨h, hP⟩
    · exfalso
      have ht : t%2=0 := by omega
      have hAll (x : ZMod (2*L)) (hx : x ∈ ({a,b,c} : Set _)) : x.val%2 = a.val%2 := by
        rw [hSet] at hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · rfl
        · exact add_even_preserves_parity a ht
        · exact add_even_preserves_parity a (by omega)
      obtain ⟨⟨x, hx, hx0⟩, ⟨y, hy, hy1⟩⟩ := hP
      have hX := hAll x hx
      have hY := hAll y hy
      omega
  · rintro ⟨h, hP⟩
    refine ⟨(triple_hits_iff (by omega : 0 < 2*L) hab hac hbc).mpr (Or.inl ⟨hEven, ?_⟩), hP⟩
    rwa [hhalf]

/-- For odd modulus, three sites hit every proper half-length progression
exactly when they are equally spaced. -/
theorem odd_triple_hitsProper_iff {N : ℕ} (hN : 3 ≤ N) (hOdd : Odd N)
    {a b c : ZMod N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    HitsProper N (N/2) {a,b,c} ↔
      ∃ t : ℕ, 0 < t ∧ N = 3*t ∧
        ({a,b,c} : Set (ZMod N)) = {a,a+(t : ZMod N),a+(↑(2*t) : ZMod N)} :=
  (hitsProper_odd_half_iff hN hOdd _).trans (odd_triple_hits_iff hOdd hab hac hbc)

/-! ## Minimum size at half length -/

private lemma pair_gap_bounds {N : ℕ} [NeZero N] {x : ZMod N}
    (h : HitsHalf N {0,x}) : x.val ≤ N/2 ∧ N-x.val ≤ N/2 := by
  have exclude (t : ℕ) (ht : t < N) (h0 : t ≠ 0) (hx : t ≠ x.val) :
      (t : ZMod N) ∉ ({0,x} : Set (ZMod N)) := by
    intro hm
    have hv : (t : ZMod N).val = t := ZMod.val_natCast_of_lt ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with hm | hm
    · have he := congrArg (fun q : ZMod N => q.val) hm
      rw [hv, ZMod.val_zero] at he
      exact h0 he
    · have he := congrArg (fun q : ZMod N => q.val) hm
      rw [hv] at he
      exact hx he
  have hx := x.val_lt
  have h₁ := gap_le_half (lo := 0) (hi := x.val) h
    (fun t ht ht' => exclude t (by omega) (by omega) (by omega))
  have h₂ := gap_le_half (lo := x.val) (hi := N) h
    (fun t ht ht' => exclude t ht' (by omega) (by omega))
  exact ⟨by omega, h₂⟩

/-- Two sites can hit every half-length unit-step progression only at even
modulus, and then the sites must be antipodal. -/
theorem half_hitting_pair_is_antipodal {N : ℕ} (hN : 0 < N) {a b : ZMod N}
    (h : HitsHalf N {a,b}) : Even N ∧ b = a + (↑(N/2) : ZMod N) := by
  let _ : NeZero N := ⟨hN.ne'⟩
  have hshift : HitsHalf N {0,b-a} := by
    simpa only [Set.image_insert_eq, Set.image_singleton, Units.val_one, one_mul,
      add_neg_cancel, sub_eq_add_neg] using hits_affine h 1 (-a)
  obtain ⟨h₁,h₂⟩ := pair_gap_bounds hshift
  have hv := (b-a).val_lt
  have hEven : Even N := Nat.even_iff.mpr (by omega)
  have he : b-a = (↑(N/2) : ZMod N) :=
    ZMod.val_injective N ((show (b-a).val=N/2 by omega).trans
      (ZMod.val_natCast_of_lt (by omega)).symm)
  refine ⟨hEven, ?_⟩
  calc
    b = (b-a)+a := by ring
    _ = _ := by rw [he]; ring

/-- A pair hits every proper half-length progression at even modulus
exactly when it is antipodal and the half modulus is odd. -/
theorem proper_half_pair_iff {L : ℕ} (hL : 2 ≤ L) (a b : ZMod (2*L)) :
    HitsProper (2*L) L {a,b} ↔
      b = a+(L : ZMod (2*L)) ∧ Odd L := by
  let _ : NeZero (2*L) := ⟨by omega⟩
  rw [hitsProper_even_half_iff hL]
  constructor
  · rintro ⟨h,hP⟩
    have he := (half_hitting_pair_is_antipodal (by omega) h).2
    rw [show (2*L)/2=L by omega] at he
    refine ⟨he, ?_⟩
    by_contra hn
    have hMod : L%2=0 := by
      have hne : L%2 ≠ 1 := fun he => hn (Nat.odd_iff.mpr he)
      omega
    have hsame : b.val%2=a.val%2 := by rw [he, add_even_preserves_parity a hMod]
    have hAll (x : ZMod (2*L)) (hx : x ∈ ({a,b} : Set _)) : x.val%2=a.val%2 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact hsame
    obtain ⟨⟨x,hx,hx0⟩,⟨y,hy,hy1⟩⟩ := hP
    have hx' := hAll x hx
    have hy' := hAll y hy
    omega
  · rintro ⟨he,hOdd⟩
    have hPart := Nat.odd_iff.mp hOdd
    have hsum : b.val%2=(a.val+L)%2 := by rw [he, add_nat_parity]
    refine ⟨?_, ?_⟩
    · rw [he]
      exact antipodal_pair_hits L (by omega) a
    · by_cases ha : a.val%2=0
      · exact ⟨⟨a,by simp,ha⟩,⟨b,by simp,by omega⟩⟩
      · exact ⟨⟨b,by simp,by omega⟩,⟨a,by simp,by omega⟩⟩

/-- Minimum number of sites for proper half-length progressions in even modulus. -/
def evenMinimum (L : ℕ) : ℕ := if L%2=1 then 2 else 3

theorem evenMinimum_exact {L : ℕ} (hL : 2 ≤ L) :
    (∀ H : Finset (ZMod (2*L)), HitsProper (2*L) L (H : Set _) → evenMinimum L ≤ H.card) ∧
    (∃ H : Finset (ZMod (2*L)), HitsProper (2*L) L (H : Set _) ∧ H.card = evenMinimum L) := by
  let _ : NeZero (2*L) := ⟨by omega⟩
  classical
  constructor
  · intro H h
    obtain ⟨⟨x,hx,hx0⟩,⟨y,hy,hy1⟩⟩ := hits_step_two_meets_parities hL h
    have hxy : x ≠ y := by
      intro he
      rw [he] at hx0
      omega
    have hTwo : 2 ≤ H.card := Finset.one_lt_card.mpr ⟨x,hx,y,hy,hxy⟩
    by_cases hm : L%2=1
    · simpa only [evenMinimum, if_pos hm] using hTwo
    · rw [evenMinimum, if_neg hm]
      by_contra! hf
      obtain ⟨a,b,_,hEq⟩ := Finset.card_eq_two.mp (show H.card=2 by omega)
      have hp : HitsProper (2*L) L {a,b} := by simpa [hEq] using h
      exact hm (Nat.odd_iff.mp ((proper_half_pair_iff hL a b).mp hp).2)
  · let z : ZMod (2*L) := L
    have hz : z.val=L := ZMod.val_natCast_of_lt (by omega)
    have hOne : (1 : ZMod (2*L)).val=1 := ZMod.val_one'' (by omega)
    have h0z : (0 : ZMod (2*L)) ≠ z := by
      intro he
      have hh := congrArg (fun x : ZMod (2*L) => x.val) he
      rw [ZMod.val_zero, hz] at hh
      omega
    have hz1 : z ≠ 1 := by
      intro he
      have hh := congrArg (fun x : ZMod (2*L) => x.val) he
      rw [hz, hOne] at hh
      omega
    have h01 : (0 : ZMod (2*L)) ≠ 1 := by
      intro he
      have hh := congrArg (fun x : ZMod (2*L) => x.val) he
      rw [ZMod.val_zero, hOne] at hh
      omega
    have hop : z = (0 : ZMod (2*L)) + (L : ZMod (2*L)) := by
      rw [zero_add]
    by_cases hm : L%2=1
    · have hit := (proper_half_pair_iff hL 0 z).mpr ⟨hop,Nat.odd_iff.mpr hm⟩
      refine ⟨{0,z}, by simpa using hit, ?_⟩
      simp [evenMinimum, hm, h0z]
    · have hp : BothParities L ({0,z,1} : Set (ZMod (2*L))) := by
        refine ⟨⟨0,by simp,by rw [ZMod.val_zero,Nat.zero_mod]⟩,⟨1,by simp,?_⟩⟩
        rw [hOne]
      have hit := (even_triple_hitsProper_iff hL h0z h01 hz1).mpr ⟨Or.inl hop,hp⟩
      refine ⟨{0,z,1}, by simpa using hit, ?_⟩
      simp [evenMinimum, hm, h0z, hz1, h01]

/-- An odd modulus needs at least three sites, and at least four when
it is not divisible by three. -/
theorem oddMinimum_lower {N : ℕ} (hN : 3 ≤ N) (hOdd : Odd N)
    {H : Finset (ZMod N)} (h : HitsProper N (N/2) (H : Set _)) :
    3 ≤ H.card ∧ (¬ 3 ∣ N → 4 ≤ H.card) := by
  classical
  have hUnit := (hitsProper_odd_half_iff hN hOdd _).mp h
  have hOddMod := Nat.odd_iff.mp hOdd
  have hNoPair (a b : ZMod N) (hs : (H : Set _) ⊆ ({a,b} : Set _)) : False := by
    have he := (half_hitting_pair_is_antipodal (by omega) (hitsHalf_mono hUnit hs)).1
    have hEvenMod := Nat.even_iff.mp he
    omega
  have hThree : 3 ≤ H.card := by
    by_contra! ht
    by_cases hone : H.card ≤ 1
    · obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp hone
      apply hNoPair a a
      intro x hx
      exact Set.mem_insert_iff.mpr (Or.inl (Finset.mem_singleton.mp (ha hx)))
    · obtain ⟨a,b,_,hEq⟩ := Finset.card_eq_two.mp (show H.card=2 by omega)
      apply hNoPair a b
      simp [hEq]
  refine ⟨hThree, ?_⟩
  intro hn
  by_contra! hFew
  obtain ⟨a,b,c,hab,hac,hbc,hEq⟩ := Finset.card_eq_three.mp (show H.card=3 by omega)
  have hHit : HitsProper N (N/2) {a,b,c} := by simpa [hEq] using h
  obtain ⟨t,_,ht,_⟩ := (odd_triple_hitsProper_iff hN hOdd hab hac hbc).mp hHit
  exact hn ⟨t, ht⟩

/-- Three equally spaced sites attain the lower bound at every positive
odd multiple of three. -/
theorem oddMinimum_three_attained {N : ℕ} (hN : 3 ≤ N) (hOdd : Odd N) (h3 : 3 ∣ N) :
    ∃ H : Finset (ZMod N), HitsProper N (N/2) (H : Set _) ∧ H.card=3 := by
  obtain ⟨t, htN⟩ := h3
  subst N
  have ht : 0 < t := by omega
  let _ : NeZero (3*t) := ⟨by omega⟩
  classical
  have hne {p q : ℕ} (hp : p < 3*t) (hq : q < 3*t) (hne : p ≠ q) :
      (p : ZMod (3*t)) ≠ (q : ZMod (3*t)) := by
    intro he
    have hv := congrArg (fun x : ZMod (3*t) => x.val) he
    rw [ZMod.val_natCast_of_lt hp, ZMod.val_natCast_of_lt hq] at hv
    exact hne hv
  have h01 : (0 : ZMod (3*t)) ≠ (t : ZMod (3*t)) := by
    simpa only [Nat.cast_zero] using hne (p := 0) (q := t) (by omega) (by omega) (by omega)
  have h02 : (0 : ZMod (3*t)) ≠ (↑(2*t) : ZMod (3*t)) := by
    simpa only [Nat.cast_zero] using hne (p := 0) (q := 2*t) (by omega) (by omega) (by omega)
  have h12 : (t : ZMod (3*t)) ≠ (↑(2*t) : ZMod (3*t)) :=
    hne (by omega) (by omega) (by omega)
  refine ⟨{0,(t : ZMod (3*t)),(↑(2*t) : ZMod (3*t))}, ?_, ?_⟩
  · have hh := (equally_spaced_hits_iff t ((3*t)/2) ht 0).mpr (by omega)
    apply (hitsProper_odd_half_iff hN hOdd _).mpr
    simpa only [Finset.coe_insert, Finset.coe_singleton, zero_add, HitsHalf] using hh
  · exact Finset.card_eq_three.mpr ⟨0,(t : ZMod (3*t)),(↑(2*t) : ZMod (3*t)),h01,h02,h12,rfl⟩

/-! ## Dilating hitting sets inside a cyclic group -/

/-- Multiplication by t maps ZMod m into the subgroup of multiples of t in ZMod (m*t). -/
def dilate (m t : ℕ) : ZMod m →+ ZMod (m*t) :=
  ZMod.lift m ⟨zmultiplesHom _ (t : ZMod (m*t)), by
    change (m : ℤ) • (t : ZMod (m*t)) = 0
    rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]⟩

private lemma dilate_intCast (m t : ℕ) (x : ℤ) :
    dilate m t (x : ZMod m) = (x : ZMod (m*t))*(t : ZMod (m*t)) := by
  simp [dilate, zsmul_eq_mul]

theorem dilate_injective (m : ℕ) {t : ℕ} (ht : 0 < t) : Function.Injective (dilate m t) := by
  apply (ZMod.lift_injective (n := m)).mpr
  intro x hx
  change x • (t : ZMod (m*t)) = 0 at hx
  have he : (↑(x*(t : ℤ)) : ZMod (m*t)) = 0 := by
    rw [Int.cast_mul, Int.cast_natCast]
    rwa [zsmul_eq_mul] at hx
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x*(t : ℤ)) (m*t)).mp he
  have htn : (t : ℤ) ≠ 0 := by exact_mod_cast ht.ne'
  have hd : (m : ℤ) ∣ x := by
    refine ⟨q,mul_right_cancel₀ htn ?_⟩
    rw [Nat.cast_mul] at hq
    calc
      _ = (↑m * ↑t) * q := hq
      _ = _ := by ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x m).mpr hd

private lemma dilate_of_zero_projection (m t : ℕ) {x : ZMod (m*t)}
    (hx : (ZMod.castHom (dvd_mul_left t m) (ZMod t)) x = 0) :
    ∃ y : ZMod m, dilate m t y = x := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  have hz : (z : ZMod t) = 0 := by simpa only [map_intCast] using hx
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z t).mp hz
  refine ⟨(q : ZMod m),?_⟩
  calc
    _ = (q : ZMod (m*t))*(t : ZMod (m*t)) := dilate_intCast m t q
    _ = (t : ZMod (m*t))*(q : ZMod (m*t)) := mul_comm _ _
    _ = (↑((t : ℤ)*q) : ZMod (m*t)) := by rw [Int.cast_mul, Int.cast_natCast]
    _ = _ := congrArg (fun v : ℤ => (v : ZMod (m*t))) hq.symm

private lemma dilate_reduce_modulus (m t : ℕ) (x : ZMod (m*t)) :
    dilate m t ((ZMod.castHom (dvd_mul_right m t) (ZMod m)) x) =
      x * (t : ZMod (m*t)) := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, dilate_intCast]

/-- An invertible-step progression of length t*k contains k successive
visits to the subgroup of multiples of t. After rescaling these visits
form an invertible-step progression in ZMod m. -/
theorem hits_dilate {m t k : ℕ} (ht : 0 < t) {H : Set (ZMod m)}
    (h : Hits m k H) : Hits (m*t) (t*k) (dilate m t '' H) := by
  let _ : NeZero t := ⟨ht.ne'⟩
  intro u a
  let πt := ZMod.castHom (dvd_mul_left t m) (ZMod t)
  let ut := Units.map πt.toMonoidHom u
  let r := (-(πt a) * (↑(ut⁻¹) : ZMod t)).val
  have hr : r < t := ZMod.val_lt _
  let b := a+(r : ZMod (m*t))*(u : ZMod (m*t))
  have hb : πt b = 0 := by
    dsimp only [b]
    rw [map_add, map_mul, map_natCast]
    change πt a+(r : ZMod t)*(ut : ZMod t) = 0
    have hr' : (r : ZMod t) = -(πt a)*(↑(ut⁻¹) : ZMod t) := ZMod.natCast_zmod_val _
    rw [hr', mul_assoc, ut.inv_mul, mul_one, add_neg_cancel]
  obtain ⟨x,hx⟩ := dilate_of_zero_projection m t hb
  let πm := ZMod.castHom (dvd_mul_right m t) (ZMod m)
  let v := Units.map πm.toMonoidHom u
  obtain ⟨i,hi,hH⟩ := h v x
  have hv : dilate m t (v : ZMod m) = (u : ZMod (m*t))*(t : ZMod (m*t)) :=
    dilate_reduce_modulus m t _
  refine ⟨r+t*i, ?_, x + (i : ZMod m)*(v : ZMod m), hH, ?_⟩
  · calc
      _ < t*(i+1) := by rw [Nat.mul_succ]; omega
      _ ≤ t*k := Nat.mul_le_mul_left _ (by omega)
  · calc
      _ = dilate m t x + (i : ZMod (m*t))*dilate m t (v : ZMod m) := by
        rw [map_add, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
      _ = a+(↑(r+t*i) : ZMod (m*t))*(u : ZMod (m*t)) := by
        rw [hx,hv,Nat.cast_add,Nat.cast_mul]
        dsimp only [b]
        ring

/-- At lengths divisible by t, the dilation criterion is an equivalence. -/
theorem hits_dilate_iff {m t k : ℕ} (hm : 0 < m) (ht : 0 < t) (H : Set (ZMod m)) :
    Hits (m*t) (t*k) (dilate m t '' H) ↔ Hits m k H := by
  let _ : NeZero (m*t) := ⟨(Nat.mul_pos hm ht).ne'⟩
  refine ⟨?_, hits_dilate ht⟩
  intro h v a
  obtain ⟨u,hu⟩ := ZMod.unitsMap_surjective (dvd_mul_right m t) v
  let πt := ZMod.castHom (dvd_mul_left t m) (ZMod t)
  have hπ (x : ZMod m) : πt (dilate m t x) = 0 := by
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
    rw [dilate_intCast, map_mul, map_natCast, ZMod.natCast_self, mul_zero]
  obtain ⟨i,hi,y,hy,he⟩ := h u (dilate m t a)
  have hImg := congrArg πt he
  rw [hπ, map_add, hπ,map_mul,map_natCast,zero_add] at hImg
  have hup : IsUnit (πt (u : ZMod (m*t))) := (Units.map πt.toMonoidHom u).isUnit
  have hzero : (i : ZMod t) = 0 := hup.mul_left_inj.mp (by rw [zero_mul]; exact hImg.symm)
  obtain ⟨j,hj⟩ := (ZMod.natCast_eq_zero_iff i t).mp hzero
  have hjlt : j < k := by
    by_contra! he
    have hh := Nat.mul_le_mul_left t he
    omega
  have huv : dilate m t (v : ZMod m) = (u : ZMod (m*t))*(t : ZMod (m*t)) := by
    have hco := congrArg (fun q : (ZMod m)ˣ => (q : ZMod m)) hu
    change (ZMod.castHom (dvd_mul_right m t) (ZMod m)) (u : ZMod (m*t)) = _ at hco
    rw [← hco]
    exact dilate_reduce_modulus m t _
  have hresult : dilate m t (a+(j : ZMod m)*(v : ZMod m)) = dilate m t y := by
    calc
      _ = dilate m t a + (j : ZMod (m*t))*dilate m t (v : ZMod m) := by
        rw [map_add, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
      _ = dilate m t a + (i : ZMod (m*t))*(u : ZMod (m*t)) := by
        rw [huv,hj,Nat.cast_mul]
        ring
      _ = _ := he.symm
  exact ⟨j,hjlt,(dilate_injective m ht hresult).symm ▸ hy⟩

private def hittingFive : Finset (ZMod 5) := {0,1,2,3}

private def hittingSeven : Finset (ZMod 7) := {0,1,2,4}

private lemma hittingFive_card : hittingFive.card = 4 := by decide

private lemma hittingSeven_card : hittingSeven.card = 4 := by decide

private lemma hittingFive_valid : Hits 5 2 (hittingFive : Set _) := by
  have hc : ∀ (u : (ZMod 5)ˣ) (a : ZMod 5), ∃ i : Fin 2,
      a+(i.val : ZMod 5)*(u : ZMod 5) ∈ hittingFive := by decide
  intro u a
  obtain ⟨i,hi⟩ := hc u a
  exact ⟨i.val,i.isLt,hi⟩

private lemma hittingSeven_valid : Hits 7 3 (hittingSeven : Set _) := by
  have hc : ∀ (u : (ZMod 7)ˣ) (a : ZMod 7), ∃ i : Fin 3,
      a+(i.val : ZMod 7)*(u : ZMod 7) ∈ hittingSeven := by decide
  intro u a
  obtain ⟨i,hi⟩ := hc u a
  exact ⟨i.val,i.isLt,hi⟩

private lemma proper_half_hitting_lift {m t k size : ℕ} (hN : 3 ≤ m*t) (hOdd : Odd (m*t))
    (ht : 0 < t) (hlen : t*k ≤ (m*t)/2) {B : Finset (ZMod m)} (hcard : B.card = size)
    (hB : Hits m k (B : Set _)) :
    ∃ H : Finset (ZMod (m*t)), HitsProper (m*t) ((m*t)/2) (H : Set _) ∧ H.card = size := by
  classical
  let H := B.image (dilate m t)
  have hh := hits_dilate ht hB
  have hH : HitsHalf (m*t) (H : Set _) := by
    intro u a
    obtain ⟨i,hi,hm⟩ := hh u a
    refine ⟨i,hi.trans_le hlen,?_⟩
    change a+(i : ZMod (m*t))*(u : ZMod (m*t)) ∈
      (↑(B.image (dilate m t)) : Set (ZMod (m*t)))
    rwa [Finset.coe_image]
  refine ⟨H,(hitsProper_odd_half_iff hN hOdd _).mpr hH,?_⟩
  exact (Finset.card_image_of_injective _ (dilate_injective m ht)).trans hcard

/-- For odd modulus divisible by five or seven, four sites suffice. -/
theorem oddMinimum_four_attained {N : ℕ} (hN : 3 ≤ N) (hOdd : Odd N)
    (hd : 5 ∣ N ∨ 7 ∣ N) :
    ∃ H : Finset (ZMod N), HitsProper N (N/2) (H : Set _) ∧ H.card=4 := by
  rcases hd with hd | hd
  · obtain ⟨t,ht⟩ := hd
    subst N
    exact proper_half_hitting_lift hN hOdd (by omega) (by omega) hittingFive_card hittingFive_valid
  · obtain ⟨t,ht⟩ := hd
    subst N
    exact proper_half_hitting_lift hN hOdd (by omega) (by omega) hittingSeven_card hittingSeven_valid

/-- Four is the exact minimum for odd multiples of five or seven that
are not multiples of three. -/
theorem oddMinimum_four_exact {N : ℕ} (hN : 3 ≤ N) (hOdd : Odd N) (h3 : ¬ 3 ∣ N)
    (hd : 5 ∣ N ∨ 7 ∣ N) :
    (∀ H : Finset (ZMod N), HitsProper N (N/2) (H : Set _) → 4 ≤ H.card) ∧
      (∃ H : Finset (ZMod N), HitsProper N (N/2) (H : Set _) ∧ H.card=4) :=
  ⟨fun _ h => (oddMinimum_lower hN hOdd h).2 h3, oddMinimum_four_attained hN hOdd hd⟩

/-! ## Lower bounds from simultaneous approximation -/

/-- A Dirichlet pigeonhole argument puts a small nonempty set in a short
interval after an invertible affine map. The sample size can be any P for
which positive integers below P are coprime to the modulus. -/
theorem affine_interval_of_small_card {N P : ℕ} (hN : 2 ≤ N)
    (hCoprime : ∀ d : ℕ, 0 < d → d < P → d.Coprime N)
    {H : Finset (ZMod N)} (hH : H.Nonempty) (hP : 4^(H.card-1) < P) :
    ∃ (u : (ZMod N)ˣ) (s : ZMod N), ∀ x ∈ H,
      ((u : ZMod N)*x+s).val ≤ 2*((N+3)/4)-2 := by
  let _ : NeZero N := ⟨by omega⟩
  classical
  obtain ⟨x₀,h₀⟩ := hH
  let R := H.erase x₀
  let w := (N+3)/4
  have hw : 0 < w := by dsimp [w]; omega
  have hNw : N ≤ 4*w := by dsimp [w]; omega
  let code (a : Fin P) (x : R) : Fin 4 :=
    ⟨(((a.val : ZMod N)*(x.val-x₀)).val)/w, (Nat.div_lt_iff_lt_mul hw).mpr
      ((ZMod.val_lt ((a.val : ZMod N)*(x.val-x₀))).trans_le hNw)⟩
  have hcard : Fintype.card (R → Fin 4) = 4^(H.card-1) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    change 4^(H.erase x₀).card = _
    rw [Finset.card_erase_of_mem h₀]
  have hNI : ¬ Function.Injective code := by
    intro hinj
    have hc := Fintype.card_le_of_injective code hinj
    rw [Fintype.card_fin, hcard] at hc
    exact hP.not_ge hc
  obtain ⟨a,b,hab,hor⟩ : ∃ a b : Fin P, code a = code b ∧ b.val < a.val := by
    obtain ⟨a,b,he,hn⟩ := Function.not_injective_iff.mp hNI
    have hv : a.val ≠ b.val := fun h => hn (Fin.ext h)
    rcases lt_or_gt_of_ne hv with ht | ht
    · exact ⟨b,a,he.symm,ht⟩
    · exact ⟨a,b,he,ht⟩
  let d := a.val-b.val
  have hd : 0 < d := by dsimp [d]; omega
  have hdp : d < P := by
    have ha := a.isLt
    dsimp [d]
    omega
  let u := ZMod.unitOfCoprime d (hCoprime d hd hdp)
  have hu : (u : ZMod N) = (d : ZMod N) := ZMod.coe_unitOfCoprime _ _
  let s : ZMod N := -((u : ZMod N)*x₀) + (↑(w-1) : ZMod N)
  refine ⟨u,s,?_⟩
  intro x hx
  have hfit : ∃ z : ℕ, z ≤ 2*w-2 ∧ (z : ZMod N) = (u : ZMod N)*x+s := by
    by_cases hxx : x=x₀
    · refine ⟨w-1,by omega,?_⟩
      dsimp [s]
      rw [hxx]
      ring
    · have hxR : x ∈ R := Finset.mem_erase.mpr ⟨hxx,hx⟩
      let A := ((a.val : ZMod N)*(x-x₀)).val
      let B := ((b.val : ZMod N)*(x-x₀)).val
      let ar := A%w
      let br := B%w
      have hq : A/w=B/w := congrArg Fin.val (congrFun hab ⟨x,hxR⟩)
      have hA : ar+w*(A/w)=A := Nat.mod_add_div A w
      have hB : br+w*(B/w)=B := Nat.mod_add_div B w
      rw [hq] at hA
      have har : ar < w := Nat.mod_lt _ hw
      have hbr : br < w := Nat.mod_lt _ hw
      have hsum : A+br=B+ar := by omega
      have hcast := congrArg (fun n : ℕ => (n : ZMod N)) hsum
      simp only [Nat.cast_add] at hcast
      have hca : (A : ZMod N) = (a.val : ZMod N)*(x-x₀) := ZMod.natCast_zmod_val _
      have hcb : (B : ZMod N) = (b.val : ZMod N)*(x-x₀) := ZMod.natCast_zmod_val _
      refine ⟨w-1-br+ar,by omega,?_⟩
      calc
        _ = (↑(w-1) : ZMod N)-(br : ZMod N)+(ar : ZMod N) := by
          rw [Nat.cast_add, Nat.cast_sub (show br ≤ w-1 by omega)]
        _ = (↑(w-1) : ZMod N)+(A : ZMod N)-(B : ZMod N) := by
          linear_combination -hcast
        _ = (u : ZMod N)*x+s := by
          dsimp only [s]
          rw [hca,hcb,hu]
          dsimp only [d]
          rw [Nat.cast_sub hor.le]
          ring
  obtain ⟨z,hz,he⟩ := hfit
  have hw' : 2*w-2 < N := by dsimp [w]; omega
  rw [← he, ZMod.val_natCast_of_lt (hz.trans_lt hw')]
  exact hz

/-- Every half-length hitting set has enough sites to account for the
least prime divisor of the modulus. In particular the number of sites
is at least logarithmic in a prime modulus. -/
theorem minFac_le_four_pow_of_half_hits {N : ℕ} (hN : 2 ≤ N)
    {H : Finset (ZMod N)} (h : HitsHalf N (H : Set _)) :
    N.minFac ≤ 4^(H.card-1) := by
  let _ : NeZero N := ⟨by omega⟩
  have hC (d : ℕ) (hd : 0 < d) (hbelow : d < N.minFac) : d.Coprime N := by
    apply Nat.coprime_of_dvd
    intro q hq hqd hqN
    have h₁ := Nat.minFac_le_of_dvd hq.two_le hqN
    have h₂ := Nat.le_of_dvd hd hqd
    omega
  by_contra! hp
  obtain ⟨j,hj,hjmem⟩ := h 1 0
  have hH : H.Nonempty := ⟨_,hjmem⟩
  obtain ⟨u,s,hh⟩ := affine_interval_of_small_card hN hC hH hp
  let w := (N+3)/4
  have hhit := hits_affine h u s
  obtain ⟨i,hi,x,hx,he⟩ := hhit 1 (↑(2*w-1) : ZMod N)
  have hval : (↑(2*w-1+i) : ZMod N).val = 2*w-1+i := by
    apply ZMod.val_natCast_of_lt
    dsimp [w]
    omega
  have hright : (u : ZMod N)*x+s = (↑(2*w-1+i) : ZMod N) := by
    simpa only [Nat.cast_add,Units.val_one,mul_one] using he
  have hf := hh x hx
  rw [hright,hval] at hf
  have hw : 0 < w := by dsimp [w]; omega
  change 2*w-1+i ≤ 2*w-2 at hf
  omega

/-- In prime modulus, p itself is bounded by four to the number of
sites minus one. This applies to hitting all proper half-length progressions. -/
theorem prime_le_four_pow_of_proper_half_hits {p : ℕ} (hp : p.Prime)
    {H : Finset (ZMod p)} (h : HitsProper p (p/2) (H : Set _)) :
    p ≤ 4^(H.card-1) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hh : HitsHalf p (H : Set _) := hitsProper_to_units h (by omega)
  have hbound := minFac_le_four_pow_of_half_hits hp.two_le hh
  rwa [hp.minFac_eq] at hbound

/-- Counting ordered samples gives a hitting set whenever their bad subsets
have total cardinality strictly smaller than the sample space. -/
theorem exists_finset_hits_of_card_mul_pow_lt {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) (length samples : ℕ) (hsize : ∀ S ∈ E, S.card = length)
    (hspace : E.card * (Fintype.card α - length)^samples < (Fintype.card α)^samples) :
    ∃ H : Finset α, H.card ≤ samples ∧ ∀ S ∈ E, ∃ x ∈ S, x ∈ H := by
  classical
  let emb (S : Finset α) : (Fin samples → ↥(Sᶜ : Finset α)) ↪ (Fin samples → α) :=
    ⟨fun f i => (f i).val, fun f g h => funext fun i => Subtype.ext (congrFun h i)⟩
  let bad (S : Finset α) : Finset (Fin samples → α) := Finset.univ.map (emb S)
  have hbad (S : Finset α) (hS : S ∈ E) :
      (bad S).card ≤ (Fintype.card α - length)^samples := by
    change (Finset.univ.map (emb S)).card ≤ _
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, Finset.card_compl, hsize S hS]
  have htotal : (E.biUnion bad).card < (Finset.univ : Finset (Fin samples → α)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact (Finset.card_biUnion_le_card_mul E bad _ hbad).trans_lt hspace
  obtain ⟨f, _, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card htotal
  refine ⟨Finset.univ.image f, Finset.card_image_le.trans_eq (by simp), ?_⟩
  intro S hS
  by_contra! hmiss
  apply hf
  rw [Finset.mem_biUnion]
  refine ⟨S, hS, Finset.mem_map.mpr ?_⟩
  let g (i : Fin samples) : ↥(Sᶜ : Finset α) :=
    ⟨f i, Finset.mem_compl.mpr (fun hi => hmiss (f i) hi
      (Finset.mem_image_of_mem f (Finset.mem_univ i)))⟩
  exact ⟨g, Finset.mem_univ g, rfl⟩

/-- There is a logarithmic-size set meeting every proper half-length
progression in every cyclic group of order at least two. -/
theorem exists_proper_half_hitting_finset {N : ℕ} (hN : 2 ≤ N) :
    ∃ H : Finset (ZMod N), H.card ≤ 4 * (Nat.log 2 N + 1) ∧
      HitsProper N (N / 2) (H : Set (ZMod N)) := by
  classical
  let _ : NeZero N := ⟨by omega⟩
  let P := (Finset.univ : Finset (ZMod N × ZMod N)).filter
    (fun q => N / 2 ≤ addOrderOf q.2)
  let prog (q : ZMod N × ZMod N) : Finset (ZMod N) :=
    Finset.univ.image (fun i : Fin (N / 2) => q.1 + (i.val : ZMod N) * q.2)
  let E := P.image prog
  have hcard (S : Finset (ZMod N)) (hS : S ∈ E) : S.card = N / 2 := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hS
    have hq' : N / 2 ≤ addOrderOf q.2 := (Finset.mem_filter.mp hq).2
    change (Finset.univ.image _).card = _
    rw [Finset.card_image_of_injective _ ((proper_iff_distinct _ _ _).mp hq')]
    simp
  have hE : E.card ≤ N^2 := by
    calc
      E.card ≤ P.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (ZMod N × ZMod N)).card := Finset.card_filter_le _ _
      _ = N^2 := by simp [Fintype.card_prod, ZMod.card, pow_two]
  let b := N - N / 2
  let s := Nat.log 2 N + 1
  have hb : 0 < b := by dsimp [b]; omega
  have hle : 3 * b ≤ 2 * N := by dsimp [b]; omega
  have hp := Nat.pow_le_pow_left hle 4
  rw [mul_pow, mul_pow] at hp
  norm_num at hp
  have hfour : 4 * b^4 ≤ N^4 := by omega
  have hpow := Nat.pow_le_pow_left hfour s
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  have hlog : N < 2^s := Nat.lt_pow_succ_log_self (by decide) N
  have hsquare : N^2 < 4^s := by
    calc
      N^2 < (2^s)^2 := Nat.pow_lt_pow_left hlog (by decide)
      _ = 4^s := by rw [← pow_mul, Nat.mul_comm s 2, pow_mul]; norm_num
  have hspace : E.card * (Fintype.card (ZMod N) - N / 2)^(4*s) <
      (Fintype.card (ZMod N))^(4*s) := by
    rw [ZMod.card]
    change E.card * b^(4*s) < N^(4*s)
    exact ((Nat.mul_le_mul_right _ hE).trans_lt
      (Nat.mul_lt_mul_of_pos_right hsquare (pow_pos hb _))).trans_le hpow
  obtain ⟨H, hH, hhit⟩ := exists_finset_hits_of_card_mul_pow_lt E (N / 2) (4*s) hcard hspace
  refine ⟨H, hH, ?_⟩
  intro a d hd
  have hpair : (a, d) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
  obtain ⟨x, hx, hxH⟩ := hhit (prog (a, d)) (Finset.mem_image_of_mem prog hpair)
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨i.val, i.isLt, hxH⟩

/-- For odd moduli, the least prime factor controls both logarithmic bounds
on the number of sites needed to hit all proper half-length progressions. -/
theorem odd_proper_half_hitting_log_bounds {N : ℕ} (hN : 3 ≤ N) (hOdd : Odd N) :
    (∀ H : Finset (ZMod N), HitsProper N (N / 2) (H : Set _) →
      N.minFac ≤ 4^(H.card-1)) ∧
    (∃ H : Finset (ZMod N), HitsProper N (N / 2) (H : Set _) ∧
      H.card ≤ 4 * (Nat.log 2 N.minFac + 1)) := by
  refine ⟨fun H h => minFac_le_four_pow_of_half_hits (by omega)
    ((hitsProper_odd_half_iff hN hOdd _).mp h), ?_⟩
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨B, hBcard, hB⟩ := exists_proper_half_hitting_finset hp.two_le
  have hBu : Hits p (p/2) (B : Set _) := hitsProper_to_units hB (by omega)
  obtain ⟨t, ht⟩ := Nat.minFac_dvd N
  have htpos : 0 < t := by
    by_contra! h
    have htzero : t = 0 := by omega
    simp [htzero] at ht
    omega
  have hpt : t * (p/2) ≤ (p*t)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    calc
      (t * (p/2)) * 2 = (2 * (p/2)) * t := by ac_rfl
      _ ≤ p*t := Nat.mul_le_mul_right t (by omega)
  obtain ⟨H, hH, hcard⟩ :=
    proper_half_hitting_lift (ht ▸ hN) (ht ▸ hOdd) htpos hpt rfl hBu
  have hex : ∃ H : Finset (ZMod (p*t)), HitsProper (p*t) ((p*t)/2) (H : Set _) ∧
      H.card ≤ 4 * (Nat.log 2 p + 1) :=
    ⟨H, hH, hcard.le.trans hBcard⟩
  change ∃ H : Finset (ZMod N), HitsProper N (N/2) (H : Set _) ∧
    H.card ≤ 4 * (Nat.log 2 p + 1)
  exact ht.symm ▸ hex

/-- Translates of the vectors with minimum coordinate zero give a packing
bound for half-length progression hitting sets. -/
theorem minFac_mul_quarter_volume_le_of_half_hits {N : ℕ} (hN : 2 ≤ N)
    {H : Finset (ZMod N)} (h : HitsHalf N (H : Set _)) :
    N.minFac * ((((N-1)/4)+1)^H.card - ((N-1)/4)^H.card) ≤ N^(H.card-1) := by
  classical
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨i, _, hi⟩ := h 1 0
  let b : H := ⟨_, hi⟩
  let w := (N-1)/4
  let P := N.minFac
  let F := H → Fin (w+1)
  let V : Finset F := Finset.univ.filter (fun v => ∃ x : H, v x = 0)
  let D := ↥V
  let B := ↥(H.erase b.val)
  let digit (v : D) (x : H) : ℕ := (v.val x).val
  have hbound (v : D) (x : H) : digit v x ≤ w := Nat.le_of_lt_succ (v.val x).isLt
  have hzero (v : D) : ∃ x : H, digit v x = 0 := by
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp v.property).2
    exact ⟨x, congrArg Fin.val hx⟩
  let code (a : Fin P × D) (x : B) : ZMod N :=
    (a.1.val : ZMod N) * (x.val - b.val) +
      (digit a.2 ⟨x.val, Finset.mem_of_mem_erase x.property⟩ : ZMod N) - (digit a.2 b : ZMod N)
  have h2w : 2*w < N := by dsimp [w]; omega
  have same_rel {a c : Fin P × D} (he : code a = code c) (x : H) :
      ((a.1.val : ZMod N) - (c.1.val : ZMod N)) * (x.val-b.val) =
        (digit c.2 x : ZMod N) - (digit a.2 x : ZMod N) +
          (digit a.2 b : ZMod N) - (digit c.2 b : ZMod N) := by
    by_cases hx : x.val = b.val
    · have hx' : x = b := Subtype.ext hx
      rw [hx']
      ring
    · let y : B := ⟨x.val, Finset.mem_erase.mpr ⟨hx,x.property⟩⟩
      have hc := congrFun he y
      change (a.1.val : ZMod N) * (x.val - b.val) +
          (digit a.2 x : ZMod N) - (digit a.2 b : ZMod N) =
        (c.1.val : ZMod N) * (x.val - b.val) +
          (digit c.2 x : ZMod N) - (digit c.2 b : ZMod N) at hc
      linear_combination hc
  have no_lt (a c : Fin P × D) (he : code a = code c) (hlt : c.1.val < a.1.val) : False := by
    let q := a.1.val-c.1.val
    have hq : 0 < q := by dsimp [q]; omega
    have hqP : q < P := (Nat.sub_le _ _).trans_lt a.1.isLt
    have hcop : q.Coprime N := by
      apply Nat.coprime_of_dvd
      intro p hp hpq hpN
      exact (Nat.minFac_le_of_dvd hp.two_le hpN).not_gt ((Nat.le_of_dvd hq hpq).trans_lt hqP)
    let u := ZMod.unitOfCoprime q hcop
    let s := -(u : ZMod N)*b.val - (digit a.2 b : ZMod N) +
      (digit c.2 b : ZMod N) + (w : ZMod N)
    have hu : (u : ZMod N) = (a.1.val : ZMod N) - (c.1.val : ZMod N) := by
      rw [ZMod.coe_unitOfCoprime, Nat.cast_sub hlt.le]
    have hfit (x : H) : ((u : ZMod N)*x.val+s).val ≤ 2*w := by
      let t := w - digit a.2 x + digit c.2 x
      have ht : t ≤ 2*w := by
        dsimp [t]
        have := hbound c.2 x
        omega
      have hcast : (t : ZMod N) = (u : ZMod N)*x.val+s := by
        dsimp only [t,s]
        rw [Nat.cast_add, Nat.cast_sub (hbound a.2 x), hu]
        linear_combination -(same_rel he x)
      rw [← hcast, ZMod.val_natCast_of_lt (ht.trans_lt h2w)]
      exact ht
    obtain ⟨j,hj,x,hx,hxe⟩ := hits_affine h u s 1 (↑(2*w+1) : ZMod N)
    have heq : (u : ZMod N)*x+s = (↑(2*w+1+j) : ZMod N) := by
      simpa only [Nat.cast_add, Units.val_one, mul_one] using hxe
    have hbnd := hfit ⟨x,hx⟩
    change ((u : ZMod N)*x+s).val ≤ 2*w at hbnd
    have hjN : 2*w+1+j < N := by dsimp [w]; omega
    rw [heq, ZMod.val_natCast_of_lt hjN] at hbnd
    omega
  have hinj : Function.Injective code := by
    intro a c he
    have hc : a.1 = c.1 := Fin.ext (by
      rcases lt_trichotomy a.1.val c.1.val with hl | hl | hl
      · exact (no_lt c a he.symm hl).elim
      · exact hl
      · exact (no_lt a c he hl).elim)
    have hdigit (x : H) : (digit c.2 x : ZMod N) - (digit a.2 x : ZMod N) =
        (digit c.2 b : ZMod N) - (digit a.2 b : ZMod N) := by
      have hrel := same_rel he x
      rw [hc, sub_self, zero_mul] at hrel
      linear_combination -hrel
    obtain ⟨j, ha0⟩ := hzero a.2
    obtain ⟨k, hc0⟩ := hzero c.2
    have hcross : digit c.2 j + digit a.2 k = 0 := by
      apply Nat.eq_zero_of_dvd_of_lt
      · apply (ZMod.natCast_eq_zero_iff (digit c.2 j + digit a.2 k) N).mp
        rw [Nat.cast_add]
        have ha' := hdigit j
        have hc' := hdigit k
        rw [ha0, Nat.cast_zero] at ha'
        rw [hc0, Nat.cast_zero] at hc'
        linear_combination ha' - hc'
      · have ha' := hbound c.2 j
        have hc' := hbound a.2 k
        omega
    have hsame (x : H) : digit c.2 x = digit a.2 x := by
      have href := hdigit j
      have hn : digit c.2 j = 0 := by omega
      rw [ha0, hn, Nat.cast_zero, sub_self] at href
      have heq : (digit c.2 x : ZMod N) = (digit a.2 x : ZMod N) := by
        linear_combination hdigit x - href
      have hval := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt ((hbound c.2 x).trans_lt (by omega)),
        ZMod.val_natCast_of_lt ((hbound a.2 x).trans_lt (by omega))] at hval
    have hD : a.2 = c.2 := Subtype.ext (funext fun x => Fin.ext (hsame x).symm)
    exact Prod.ext hc hD
  let succ : (H → Fin w) ↪ F :=
    ⟨fun v x => (v x).succ, fun v z hv => funext fun x => Fin.succ_inj.mp (congrFun hv x)⟩
  have hV : Vᶜ = (Finset.univ : Finset (H → Fin w)).map succ := by
    ext v
    simp only [Finset.mem_compl, V, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      Finset.mem_map]
    constructor
    · intro hv
      exact ⟨fun x => (v x).pred (hv x), funext fun x => Fin.succ_pred (v x) (hv x)⟩
    · rintro ⟨z,rfl⟩ x
      exact Fin.succ_ne_zero _
  have hVc : Vᶜ.card = w^H.card := by
    rw [hV, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hVsum := Finset.card_add_card_compl V
  rw [hVc, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hVsum
  have hD : Fintype.card D = (w+1)^H.card - w^H.card := by
    rw [Fintype.card_coe]
    omega
  have hh := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_prod, Fintype.card_fin, hD, Fintype.card_fun, ZMod.card,
    Fintype.card_coe, Finset.card_erase_of_mem b.property] at hh
  exact hh

private theorem no_four_hits_half_eleven {H : Finset (ZMod 11)}
    (hcard : H.card = 4) (h : HitsHalf 11 (H : Set _)) : False := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨a,b,c,d,hab,_,_,_,_,_,rfl⟩ := Finset.card_eq_four.mp hcard
  let v : (ZMod 11)ˣ := Units.mk0 (b-a) (sub_ne_zero.mpr hab.symm)
  let u := v⁻¹
  let g (x : ZMod 11) := (u : ZMod 11)*x - (u : ZMod 11)*a
  have hga : g a = 0 := sub_self _
  have hgb : g b = 1 := by
    calc
      g b = (u : ZMod 11)*(b-a) := by dsimp [g]; ring
      _ = (↑(v⁻¹) : ZMod 11)*v := rfl
      _ = 1 := v.inv_mul
  have hn := hits_affine h u (-(u : ZMod 11)*a)
  have hnorm : HitsHalf 11 ({0,1,g c,g d} : Set (ZMod 11)) := by
    have he : (fun x : ZMod 11 => (u : ZMod 11)*x + (-(u : ZMod 11)*a)) = g := by
      funext x
      dsimp [g]
      ring
    rw [he] at hn
    simpa only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
      Set.image_singleton, hga, hgb] using hn
  have hcert : ∀ x y : ZMod 11, ∃ step start : Fin 11,
      step.val ≠ 0 ∧ ∀ i : Fin 5,
        (start.val : ZMod 11)+(i.val : ZMod 11)*(step.val : ZMod 11) ∉
          ({0,1,x,y} : Finset (ZMod 11)) := by decide
  obtain ⟨step,start,hstep,hm⟩ := hcert (g c) (g d)
  have hs : (step.val : ZMod 11) ≠ 0 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt step.isLt, ZMod.val_zero] at hv
    exact hstep hv
  obtain ⟨i,hi,hmem⟩ := hnorm (Units.mk0 _ hs) start.val
  apply hm ⟨i,hi⟩
  simpa only [Units.val_mk0, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] using hmem

/-- At every prime modulus of size at least 11, four sites cannot hit all
proper half-length progressions. -/
theorem five_le_card_of_prime_proper_half_hits {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    {H : Finset (ZMod p)} (h : HitsProper p (p/2) (H : Set _)) : 5 ≤ H.card := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hh := hitsProper_to_units h (by omega)
  have hthree : ¬ 3 ∣ p := by
    intro hdiv
    rcases (Nat.dvd_prime hp).mp hdiv with h1 | h3 <;> omega
  have h4 := (oddMinimum_lower (by omega) (hp.odd_of_ne_two (by omega)) h).2 hthree
  by_contra! hbad
  have hcard : H.card = 4 := by omega
  have hp13 : 13 ≤ p := by
    by_contra! hp13
    interval_cases p
    · exact no_four_hits_half_eleven hcard hh
    · exact (by decide : ¬ Nat.Prime 12) hp
  have hpack := minFac_mul_quarter_volume_le_of_half_hits hp.two_le hh
  rw [hp.minFac_eq, hcard] at hpack
  let w := (p-1)/4
  change p * ((w+1)^4-w^4) ≤ p^3 at hpack
  have hlarge : p^2 < (w+1)^4-w^4 := by
    by_cases hp21 : 21 ≤ p
    · have hw : 5 ≤ w := by dsimp [w]; omega
      have hpw : p ≤ 5*w := by dsimp [w] at *; omega
      have hpoly : (w+1)^4 = w^4 + (4*w+6)*w^2 + 4*w + 1 := by ring
      calc
        p^2 ≤ (5*w)^2 := Nat.pow_le_pow_left hpw 2
        _ = 25*w^2 := by ring
        _ < 26*w^2 := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos (by omega) _)
        _ ≤ (4*w+6)*w^2 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (w+1)^4-w^4 := by omega
    · dsimp [w]
      interval_cases p <;> first | decide | exact ((by decide : ¬ Nat.Prime _) hp).elim
  have hcontra := Nat.mul_lt_mul_of_pos_left hlarge hp.pos
  exact (not_lt_of_ge hpack) (by
    simpa only [show p*p^2 = p^3 by ring] using hcontra)

private def hittingEleven : Finset (ZMod 11) := {0,1,2,3,6}

/-- The minimum at modulus eleven is exactly five. -/
theorem proper_half_hitting_eleven_exact :
    (∀ H : Finset (ZMod 11), HitsProper 11 5 (H : Set _) → 5 ≤ H.card) ∧
    ∃ H : Finset (ZMod 11), HitsProper 11 5 (H : Set _) ∧ H.card = 5 := by
  refine ⟨fun _ h => five_le_card_of_prime_proper_half_hits (by decide) (by decide) h, ?_⟩
  have hcert : ∀ (u : (ZMod 11)ˣ) (a : ZMod 11), ∃ i : Fin 5,
      a+(i.val : ZMod 11)*(u : ZMod 11) ∈ hittingEleven := by decide
  have hH : HitsHalf 11 (hittingEleven : Set _) := by
    intro u a
    obtain ⟨i,hi⟩ := hcert u a
    exact ⟨i.val,i.isLt,hi⟩
  exact ⟨hittingEleven, (hitsProper_odd_half_iff (by decide) (by decide) _).mpr hH, by decide⟩

#print axioms proper_half_hitting_eleven_exact
#print axioms five_le_card_of_prime_proper_half_hits
#print axioms minFac_mul_quarter_volume_le_of_half_hits
#print axioms odd_proper_half_hitting_log_bounds
#print axioms exists_finset_hits_of_card_mul_pow_lt
#print axioms exists_proper_half_hitting_finset
#print axioms odd_triple_equally_spaced
#print axioms equally_spaced_hits_iff
#print axioms odd_triple_hits_iff
#print axioms even_half_mixed_forces_antipodes
#print axioms uniform_parity_or_antipodes
#print axioms hits_half_descends
#print axioms odd_half_mixed_forces_antipodes
#print axioms normalized_eq_spaced
#print axioms triple_hits_iff
#print axioms proper_iff_distinct
#print axioms hitsProper_odd_half_iff
#print axioms hitsProper_even_half_iff
#print axioms even_triple_hitsProper_iff
#print axioms odd_triple_hitsProper_iff
#print axioms half_hitting_pair_is_antipodal
#print axioms proper_half_pair_iff
#print axioms evenMinimum_exact
#print axioms oddMinimum_lower
#print axioms oddMinimum_three_attained
#print axioms hits_dilate
#print axioms hits_dilate_iff
#print axioms oddMinimum_four_exact
#print axioms affine_interval_of_small_card
#print axioms minFac_le_four_pow_of_half_hits
#print axioms prime_le_four_pow_of_proper_half_hits

end Erdos142OddSemicircle
