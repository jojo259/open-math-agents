import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

import Mathlib.Data.Fintype.EquivFin

import Mathlib.Data.Fintype.Prod

/-! Supporting lemmas for the thirteen-switch heptagon proof. Prepared for the Left to Solve Erdős 107 discussion. The complete geometric argument is in the accompanying research note. -/

namespace Erdos107SupportingGluing

def area {ι : Type*} (x y : ι → ℝ) (a b c : ι) : ℝ :=
  (x b-x a)*(y c-y a)-(y b-y a)*(x c-x a)

end Erdos107SupportingGluing

namespace Erdos107FacingChainDoubleGap

open Erdos107SupportingGluing (area)

noncomputable def slope {ι : Type*} (x y : ι → ℝ) (a b : ι) : ℝ :=
  (y b - y a) / (x b - x a)

private theorem area_identity {ι : Type*} (x y : ι → ℝ) (a b c u v : ι) :
    area x y a b c * area x y a u v -
        area x y a b u * area x y a c v +
        area x y a b v * area x y a c u = 0 := by
  unfold area
  ring

private theorem area_rotate {ι : Type*} (x y : ι → ℝ) (a b c : ι) :
    area x y c a b = area x y a b c := by
  unfold area
  ring

private theorem area_swap_first {ι : Type*} (x y : ι → ℝ) (a b c : ι) :
    area x y b a c = -area x y a b c := by
  unfold area
  ring

/-- In an initially positive triple, a clockwise switch of the first pair
forces both comparisons with the last label to switch. -/
theorem clockwise_switched_triangle {ι : Type*} (x y : ι → ℝ) (a b c u v : ι)
    (turn : 0 < area x y a b c)
    (cwA : area x y a u v < 0) (cwC : area x y c u v < 0)
    (oldAB : 0 < area x y a b u) (oldAC : 0 < area x y a c u)
    (oldBC : 0 < area x y b c u)
    (swappedAB : area x y a b v < 0)
    (genericAC : area x y a c v ≠ 0) (genericBC : area x y b c v ≠ 0) :
    area x y a c v < 0 ∧ area x y b c v < 0 := by
  have swappedAC : area x y a c v < 0 := by
    by_contra! nonneg
    have stays := lt_of_le_of_ne nonneg (Ne.symm genericAC)
    have first := mul_neg_of_pos_of_neg turn cwA
    have middle := mul_pos oldAB stays
    have last := mul_neg_of_neg_of_pos swappedAB oldAC
    linarith only [area_identity x y a b c u v, first, middle, last]
  refine ⟨swappedAC, ?_⟩
  by_contra! nonneg
  have stays := lt_of_le_of_ne nonneg (Ne.symm genericBC)
  have identity := area_identity x y c a b u v
  rw [area_rotate x y a b c, area_swap_first x y a c u, area_swap_first x y b c v,
    area_swap_first x y a c v, area_swap_first x y b c u] at identity
  have first := mul_neg_of_pos_of_neg turn cwC
  have middle := mul_pos_of_neg_of_neg (neg_lt_zero.mpr oldAC) (neg_lt_zero.mpr stays)
  have last := mul_neg_of_pos_of_neg (neg_pos.mpr swappedAC) (neg_lt_zero.mpr oldBC)
  linarith only [identity, first, middle, last]

end Erdos107FacingChainDoubleGap

namespace Erdos107RootedEndPairs

open Erdos107SupportingGluing (area)
open Erdos107FacingChainDoubleGap (clockwise_switched_triangle)

/-- In a list in which every descent continues to all later entries,
any inversion forces a descent at the last pair. -/
theorem outgoing_last_pair {n : ℕ} (rank : Fin (n + 2) → ℕ)
    (continues : ∀ i j k, i < j → j < k → rank j < rank i → rank k < rank j)
    (moved : ∃ i j, i < j ∧ rank j < rank i) :
    rank ⟨n + 1, by omega⟩ < rank ⟨n, by omega⟩ := by
  let p : Fin (n + 2) := ⟨n, by omega⟩
  let q : Fin (n + 2) := ⟨n + 1, by omega⟩
  change rank q < rank p
  have pq : p < q := by change n < n + 1; omega
  obtain ⟨i, j, ij, reversed⟩ := moved
  rcases lt_trichotomy j p with jp | equal | pj
  · exact continues j p q jp pq (continues i j p ij jp reversed)
  · rw [equal] at ij reversed
    exact continues i p q ij pq reversed
  · have jq : j = q := by
      apply Fin.ext
      have hn : n < j.val := pj
      change j.val = n + 1
      omega
    rw [jq] at ij reversed
    by_cases ip : i < p
    · by_contra! wrong
      exact (not_lt_of_ge wrong) (continues i p q ip pq (wrong.trans_lt reversed))
    · have eq : i = p := by
        apply Fin.ext
        change i.val = n
        have h₁ : i.val < n + 1 := ij
        have h₂ : ¬ i.val < n := ip
        omega
      simpa [eq] using reversed

/-- The reverse-rank rule at an earlier viewer gives the initial pair. -/
theorem incoming_first_pair {n : ℕ} (rank : Fin (n + 2) → ℕ)
    (continues : ∀ i j k, i < j → j < k → rank k < rank j → rank j < rank i)
    (moved : ∃ i j, i < j ∧ rank j < rank i) :
    rank ⟨1, by omega⟩ < rank ⟨0, by omega⟩ := by
  let p : Fin (n + 2) := ⟨0, by omega⟩
  let q : Fin (n + 2) := ⟨1, by omega⟩
  change rank q < rank p
  have pq : p < q := by change (0 : ℕ) < 1; omega
  obtain ⟨i, j, ij, reversed⟩ := moved
  rcases lt_trichotomy q i with qi | equal | iq
  · exact continues p q i pq qi (continues q i j qi ij reversed)
  · rw [← equal] at ij reversed
    exact continues p q j pq ij reversed
  · have ip : i = p := by
      apply Fin.ext
      have h : i.val < 1 := iq
      change i.val = 0
      omega
    rw [ip] at ij reversed
    by_cases qj : q < j
    · by_contra! wrong
      exact (not_lt_of_ge wrong) (continues p q j pq qj (reversed.trans_le wrong))
    · have eq : j = q := by
        apply Fin.ext
        have h₁ : 0 < j.val := ij
        have h₂ : ¬ 1 < j.val := qj
        change j.val = 1
        omega
      simpa [eq] using reversed

/-- Specialize the determinant implication to all triples of a rooted
cup. A change of its angular order forces its terminal pair to cross. -/
theorem last_pair_from_orientation {ι : Type*} {n : ℕ}
    (x y : ι → ℝ) (w : Fin (n + 2) → ι) (old later : ι)
    (rank : Fin (n + 2) → ℕ)
    (cup : ∀ i j k, i < j → j < k → 0 < area x y (w i) (w j) (w k))
    (cw : ∀ i, area x y (w i) old later < 0)
    (atOld : ∀ i j, i < j → 0 < area x y (w i) (w j) old)
    (generic : ∀ i j, i < j → area x y (w i) (w j) later ≠ 0)
    (atLater : ∀ i j, i < j → (area x y (w i) (w j) later < 0 ↔ rank j < rank i))
    (changed : ∃ i j, i < j ∧ rank j < rank i) :
    rank ⟨n + 1, by omega⟩ < rank ⟨n, by omega⟩ := by
  apply outgoing_last_pair rank _ changed
  intro i j k ij jk reversed
  have ik := ij.trans jk
  have h := clockwise_switched_triangle x y (w i) (w j) (w k) old later
    (cup i j k ij jk) (cw i) (cw k) (atOld i j ij) (atOld i k ik) (atOld j k jk)
    ((atLater i j ij).2 reversed) (generic i k ik) (generic j k jk)
  exact (atLater j k jk).1 h.2

private theorem mirror_first {ι : Type*} (x y : ι → ℝ) (a b c : ι) :
    area x (fun j => -y j) b a c = area x y a b c := by unfold area; ring

private theorem mirror_last {ι : Type*} (x y : ι → ℝ) (a b c : ι) :
    area x (fun j => -y j) a c b = area x y a b c := by unfold area; ring

private theorem mirror_outer {ι : Type*} (x y : ι → ℝ) (a b c : ι) :
    area x (fun j => -y j) c b a = area x y a b c := by unfold area; ring

/-- In the earlier direction, reflect the plane and reverse the three
marks. The same geometric implication forces the initial pair to cross. -/
theorem first_pair_from_orientation {ι : Type*} {n : ℕ}
    (x y : ι → ℝ) (w : Fin (n + 2) → ι) (earlier old : ι)
    (rank : Fin (n + 2) → ℕ)
    (cup : ∀ i j k, i < j → j < k → 0 < area x y (w i) (w j) (w k))
    (cw : ∀ i, area x y (w i) earlier old < 0)
    (atOld : ∀ i j, i < j → 0 < area x y (w i) (w j) old)
    (generic : ∀ i j, i < j → area x y (w i) (w j) earlier ≠ 0)
    (atEarlier : ∀ i j, i < j → (area x y (w i) (w j) earlier < 0 ↔ rank j < rank i))
    (changed : ∃ i j, i < j ∧ rank j < rank i) :
    rank ⟨1, by omega⟩ < rank ⟨0, by omega⟩ := by
  apply incoming_first_pair rank _ changed
  intro i j k ij jk reversed
  have ik := ij.trans jk
  have h := clockwise_switched_triangle x (fun a => -y a) (w k) (w j) (w i) old earlier
    (by rw [mirror_outer]; exact cup i j k ij jk)
    (by rw [mirror_last]; exact cw k) (by rw [mirror_last]; exact cw i)
    (by rw [mirror_first]; exact atOld j k jk) (by rw [mirror_first]; exact atOld i k ik)
    (by rw [mirror_first]; exact atOld i j ij) (by rw [mirror_first]; exact (atEarlier j k jk).2 reversed)
    (by rw [mirror_first]; exact generic i k ik) (by rw [mirror_first]; exact generic i j ij)
  exact (atEarlier i j ij).1 (by simpa only [mirror_first] using h.2)

/-- Each interior viewer chooses an incoming and an outgoing pair. With
zero-based viewers these choices lie at its own gap and the following gap. -/
def slotGap {t : ℕ} (p : Fin t × Bool) : ℕ :=
  p.1.val + if p.2 then 1 else 0

/-- The angularly lower cover mark is incoming. The two marks exchange
roles at the specified gap, if that gap is inside the list. -/
def slotOwner {t : ℕ} (cross : ℕ) (p : Fin t × Bool) : Bool :=
  if p.1.val < cross then p.2 else !p.2

theorem slot_identified {t : ℕ} {p q : Fin t × Bool}
    (gap : slotGap p = slotGap q) (side : p.2 = q.2) : p = q := by
  apply Prod.ext _ side
  apply Fin.ext
  simpa [slotGap, side] using gap

private theorem equal_codes {t cross : ℕ} {p q : Fin t × Bool}
    (gap : slotGap p = slotGap q) (owner : slotOwner cross p = slotOwner cross q) :
    p = q ∨ slotGap p = cross := by
  by_cases side : p.2 = q.2
  · exact Or.inl (slot_identified gap side)
  right
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  change a ≠ b at side
  change (if i.val < cross then a else !a) = (if j.val < cross then b else !b) at owner
  by_cases hi : i.val < cross
  · by_cases hj : j.val < cross
    · exact False.elim (side (by simpa only [if_pos hi, if_pos hj] using owner))
    · cases a <;> cases b <;> simp [slotGap] at gap ⊢ <;> omega
  · by_cases hj : j.val < cross
    · cases a <;> cases b <;> simp [slotGap] at gap ⊢ <;> omega
    · rw [if_neg hi, if_neg hj] at owner
      cases a <;> cases b <;> simp_all

/-- If the centers keep their order, gap and owner identify all 2t choices. -/
theorem stable_choices_injective {t : ℕ} {E : Type*}
    (choose : Fin t × Bool → E) (stage : E → ℕ) (owner : E → Bool)
    (whenChosen : ∀ p, stage (choose p) = slotGap p)
    (whose : ∀ p, owner (choose p) = p.2) : Function.Injective choose := by
  intro p q heq
  exact slot_identified ((whenChosen p).symm.trans ((congrArg stage heq).trans (whenChosen q)))
    ((whose p).symm.trans ((congrArg owner heq).trans (whose q)))

/-- If the cover marks cross, charge the outgoing slot at their crossing
to their own edge. This gives 2t distinct actual events at the indicated gaps. -/
theorem crossing_choices {t : ℕ} {E : Type*} (cross : ℕ) (central : E)
    (choose : Fin t × Bool → E) (stage : E → ℕ) (owner : E → Bool)
    (centralStage : stage central = cross) (different : ∀ p, choose p ≠ central)
    (whenChosen : ∀ p, stage (choose p) = slotGap p)
    (whose : ∀ p, owner (choose p) = slotOwner cross p) :
    ∃ charge : Fin t × Bool → E, Function.Injective charge ∧
      ∀ p, stage (charge p) = slotGap p := by
  let special (p : Fin t × Bool) := slotGap p = cross ∧ p.2 = true
  let charge (p : Fin t × Bool) := if special p then central else choose p
  have timed (p) : stage (charge p) = slotGap p := by
    by_cases h : special p
    · simpa [charge, h, h.1] using centralStage
    · simpa [charge, h] using whenChosen p
  refine ⟨charge, ?_, timed⟩
  intro p q heq
  have gap := (timed p).symm.trans ((congrArg stage heq).trans (timed q))
  by_cases hp : special p
  · by_cases hq : special q
    · exact slot_identified gap (hp.2.trans hq.2.symm)
    · exact False.elim (different q (by simpa [charge, hp, hq] using heq.symm))
  · by_cases hq : special q
    · exact False.elim (different p (by simpa [charge, hp, hq] using heq))
    · have same : choose p = choose q := by simpa [charge, hp, hq] using heq
      have own := (whose p).symm.trans ((congrArg owner same).trans (whose q))
      rcases equal_codes gap own with eq | atCross
      · exact eq
      · have np : p.2 ≠ true := fun h => hp ⟨atCross, h⟩
        have nq : q.2 ≠ true := fun h => hq ⟨gap.symm.trans atCross, h⟩
        exact slot_identified gap ((Bool.eq_false_iff.mpr np).trans (Bool.eq_false_iff.mpr nq).symm)

theorem minimum_changes {t : ℕ} {E : Type*} [Fintype E]
    (charge : Fin t × Bool → E) (inj : Function.Injective charge) :
    2 * t ≤ Fintype.card E := by
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective charge inj

/-- At equality, every event is in the image. Three distinct events can
never share a stage, since a slot is specified by its stage and its side. -/
theorem saturated_gap {t : ℕ} {E : Type*} [Fintype E]
    (charge : Fin t × Bool → E) (inj : Function.Injective charge)
    (card : Fintype.card E = 2 * t) (stage : E → ℕ)
    (timed : ∀ p, stage (charge p) = slotGap p)
    (a b c : E) (hab : stage a = stage b) (hbc : stage b = stage c) :
    a = b ∨ a = c ∨ b = c := by
  have bij := (Fintype.bijective_iff_injective_and_card charge).2
    ⟨inj, by simp [card, Nat.mul_comm]⟩
  obtain ⟨p, rfl⟩ := bij.2 a
  obtain ⟨q, rfl⟩ := bij.2 b
  obtain ⟨r, rfl⟩ := bij.2 c
  rw [timed, timed] at hab hbc
  by_cases pq : p.2 = q.2
  · exact Or.inl (congrArg charge (slot_identified hab pq))
  by_cases pr : p.2 = r.2
  · exact Or.inr (Or.inl (congrArg charge (slot_identified (hab.trans hbc) pr)))
  have qr : q.2 = r.2 := by cases hp : p.2 <;> cases hq : q.2 <;> cases hr : r.2 <;> simp_all
  exact Or.inr (Or.inr (congrArg charge (slot_identified hbc qr)))

theorem three_slots_cannot_span_five {cover middle penultimate last start : ℕ}
    (inBlock : start ≤ cover) (between : cover < middle) (before : middle < penultimate)
    (lastPair : penultimate < last) (inBlockLast : last ≤ start + 2) : False := by omega

/-- On the first interior witness at least three leaves lie between the
centers. The fourth and last crossing of the high center fixes the right end. -/
theorem end_leaves_touch_or_overlap_once {low high afterLow finalHigh : ℕ}
    (firstGap : afterLow + 1 = low) (room : afterLow + 3 ≤ high)
    (lastGap : finalHigh + 4 = high) : low ≤ finalHigh + 1 + 1 := by omega

/-- A crossing leaf is below both hubs, between them, or above them.
When the hubs exchange places, count its two comparisons individually. -/
def leafChanges (p q : Fin 3) : ℕ :=
  (if (0 < p.val ↔ 1 < q.val) then 0 else 1) +
  (if (1 < p.val ↔ 0 < q.val) then 0 else 1)

def betweenHubs (p : Fin 3) : ℕ := if p.val = 1 then 1 else 0

def acrossBoth (p q : Fin 3) : ℕ :=
  if (p.val = 0 ∧ q.val = 2) ∨ (p.val = 2 ∧ q.val = 0) then 1 else 0

theorem leaf_changes_at_crossing : ∀ p q : Fin 3,
    leafChanges p q = betweenHubs p + betweenHubs q + 2 * acrossBoth p q := by decide

/-- Before the cut, charge a different right mover to its last gap. From
the cut onward, charge one to its first gap. All the spanning movers are extra. -/
theorem right_movers_and_cut {R : Type*} [Fintype R] {s : ℕ} (cut : ℕ)
    (first last : R → ℕ) (ordered : ∀ r, first r ≤ last r)
    (starting finishing : Fin s → R)
    (starts : ∀ i, first (starting i) = i.val) (finishes : ∀ i, last (finishing i) = i.val)
    (spanning : Finset R) (across : ∀ r ∈ spanning, first r < cut ∧ cut ≤ last r) :
    s + spanning.card ≤ Fintype.card R := by
  classical
  let picked (i : Fin s) := if i.val < cut then finishing i else starting i
  have inj : Function.Injective picked := by
    intro i j eq
    apply Fin.ext
    by_cases hi : i.val < cut <;> by_cases hj : j.val < cut
    · simp only [picked, if_pos hi, if_pos hj] at eq
      exact (finishes i).symm.trans ((congrArg last eq).trans (finishes j))
    · simp only [picked, if_pos hi, if_neg hj] at eq
      have h := ordered (finishing i)
      rw [finishes, eq, starts] at h
      omega
    · simp only [picked, if_neg hi, if_pos hj] at eq
      have h := ordered (starting i)
      rw [starts, eq, finishes] at h
      omega
    · simp only [picked, if_neg hi, if_neg hj] at eq
      exact (starts i).symm.trans ((congrArg first eq).trans (starts j))
  have dis : Disjoint (Finset.univ.image picked) spanning := by
    rw [Finset.disjoint_left]
    intro r hr inSpan
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨lo, high⟩ := across _ inSpan
    by_cases hi : i.val < cut
    · simp only [picked, if_pos hi, finishes] at high
      omega
    · simp only [picked, if_neg hi, starts] at lo
      omega
  have bound := Finset.card_le_univ ((Finset.univ.image picked) ∪ spanning)
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ inj] at bound
  simpa using bound

/-- Each mark contributes its first edge. Those whose crossings span the
cut also contribute a different last edge. Each edge has just one right mover. -/
theorem edges_and_spanning_movers {R E : Type*} [Fintype R] [Fintype E]
    (first last : R → E) (owner : E → R) (firstOwner : ∀ r, owner (first r) = r)
    (lastOwner : ∀ r, owner (last r) = r) (spanning : Finset R)
    (two : ∀ r ∈ spanning, first r ≠ last r) :
    Fintype.card R + spanning.card ≤ Fintype.card E := by
  classical
  have firstInj : Function.Injective first := Function.LeftInverse.injective firstOwner
  have lastInj : Function.Injective last := Function.LeftInverse.injective lastOwner
  have dis : Disjoint (Finset.univ.image first) (spanning.image last) := by
    rw [Finset.disjoint_left]
    intro e ha hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, inSpan, eq⟩ := Finset.mem_image.mp hb
    have same := (lastOwner b).symm.trans ((congrArg owner eq).trans (firstOwner a))
    subst a
    exact two b inSpan eq.symm
  have bound := Finset.card_le_univ ((Finset.univ.image first) ∪ (spanning.image last))
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ firstInj,
    Finset.card_image_of_injective _ lastInj] at bound
  simpa using bound

theorem spanning_budget {s active movers edges : ℕ}
    (byGaps : s + active ≤ movers) (byEdges : movers + active ≤ edges) :
    s + 2 * active ≤ edges := by omega

/-- At nine changes, when the extreme stable four-cups overlap by at least
two ranks, each interior five-cup must use all three available leaves. -/
theorem ninth_change_tight {earlier later overlap available : ℕ}
    (oneExtra : earlier + later ≤ 6) (overlapping : 3 ≤ overlap)
    (intervalCount : available + overlap = earlier + later) (three : 3 ≤ available) :
    available = 3 ∧ overlap = 3 ∧ earlier + later = 6 := by omega

/-- A protected initial leaf has already crossed the high mark in the first
gap. A protected terminal leaf has yet to cross the low mark before the last. -/
theorem protected_end_leaves {l r lowStart highFirst lowLast highEnd : ℕ}
    (ends : highEnd < r ∧ r < l ∧ l ≤ lowStart)
    (finished : l ≤ highFirst → l ≤ highEnd)
    (unstarted : lowLast < r → lowStart < r) :
    highFirst < l ∧ r ≤ lowLast := by omega

/-- Count the leaf comparisons reversed in the two extreme gaps. The
three internal leaves at the adjacent viewer have to pass the same mark. -/
theorem protected_gap_cost {l r lowStart highStart lowFirst highFirst
    lowLast highLast lowEnd highEnd : ℕ}
    (initial : l ≤ lowStart ∧ lowStart ≤ highStart ∧ highFirst < l)
    (terminal : lowEnd ≤ highEnd ∧ highEnd < r ∧ r ≤ lowLast)
    (room : lowFirst + 3 ≤ highFirst ∧ lowLast + 3 ≤ highLast) :
    5 ≤ (lowStart - lowFirst) + (highStart - highFirst) ∧
    5 ≤ (lowLast - lowEnd) + (highLast - highEnd) := by omega

/-- The inner window and its two outer leaves all belong to the common
interval of labels crossing both marks. Each contributes two distinct edges. -/
theorem inner_window_budget {l r lowStart highFirst lowLast highEnd edges : ℕ}
    (rightEdge : highFirst < l ∧ l ≤ lowStart)
    (leftEdge : highEnd < r ∧ r ≤ lowLast)
    (inner : lowLast + 9 ≤ highFirst)
    (twoEdges : 2 * (lowStart - highEnd) ≤ edges) :
    11 ≤ lowStart - highEnd ∧ 22 ≤ edges := by omega

/-- For two secants, their difference is affine. Once it rises from a
negative value to a positive value it cannot go from nonnegative to
nonpositive across the inner two marks. -/
theorem secant_window_conflict {a b c d slope offset : ℝ}
    (outerOrder : a < d) (innerOrder : b < c)
    (left : slope * a + offset < 0) (right : 0 < slope * d + offset)
    (innerLeft : 0 ≤ slope * b + offset) (innerRight : slope * c + offset ≤ 0) :
    False := by
  have up : 0 < slope := by
    by_contra! nonpos
    have h := mul_nonpos_of_nonpos_of_nonneg nonpos (sub_nonneg.mpr outerOrder.le)
    nlinarith only [h, left, right]
  have h := mul_pos up (sub_pos.mpr innerOrder)
  nlinarith only [h, innerLeft, innerRight]

/-- For successive triples, strict separation skips a leaf in one
of the two center histories and places a leaf between their middles. -/
theorem middle_and_endpoint_spacing {a z b nextA nextZ nextB : ℕ}
    (first : a < z ∧ z < b) (next : nextA < nextZ ∧ nextZ < nextB)
    (apart : nextZ < a ∨ nextB < z) :
    nextZ + 2 ≤ z ∧ (nextA + 2 ≤ a ∨ nextB + 2 ≤ b) := by omega

theorem four_windows_need_nine {lo a z₄ z₃ z₂ z₁ b hi : ℕ}
    (start : lo < a ∧ a < z₄) (endRanks : z₁ < b ∧ b ≤ hi)
    (step₃ : z₄ + 2 ≤ z₃) (step₂ : z₃ + 2 ≤ z₂) (step₁ : z₂ + 2 ≤ z₁) :
    lo + 9 ≤ hi := by omega

theorem two_center_change_count {t covered changes : ℕ}
    (nonempty : 0 < t) (skips : t - 1 ≤ covered)
    (charged : 2 * t + covered ≤ changes) : 3 * t - 1 ≤ changes := by omega

#print axioms outgoing_last_pair
#print axioms incoming_first_pair
#print axioms last_pair_from_orientation
#print axioms first_pair_from_orientation
#print axioms stable_choices_injective
#print axioms crossing_choices
#print axioms minimum_changes
#print axioms saturated_gap
#print axioms three_slots_cannot_span_five
#print axioms end_leaves_touch_or_overlap_once
#print axioms leaf_changes_at_crossing
#print axioms right_movers_and_cut
#print axioms edges_and_spanning_movers
#print axioms spanning_budget
#print axioms ninth_change_tight
#print axioms protected_end_leaves
#print axioms protected_gap_cost
#print axioms inner_window_budget
#print axioms secant_window_conflict
#print axioms middle_and_endpoint_spacing
#print axioms four_windows_need_nine
#print axioms two_center_change_count

end Erdos107RootedEndPairs

namespace Erdos107CrossingChords

open Erdos107FacingChainDoubleGap (slope)

section Chords

variable {ι : Type*} (x y : ι → ℝ)

/-- In an affine chart the middle point is on or above the chord. -/
def Cap (a b c : ι) : Prop := slope x y b c ≤ slope x y a b

/-- All marked points horizontally between the endpoints are on or above their chord. -/
def Clear (marks : Set ι) (a b : ι) : Prop :=
  ∀ p ∈ marks, x a < x p → x p < x b → Cap x y a p b

private theorem slope_le_bound {a b c : ι} {m : ℝ}
    (ab : x a < x b) (bc : x b < x c)
    (left : slope x y a b ≤ m) (right : slope x y b c ≤ m) : slope x y a c ≤ m := by
  unfold slope at *
  rw [div_le_iff₀ (sub_pos.mpr ab)] at left
  rw [div_le_iff₀ (sub_pos.mpr bc)] at right
  rw [div_le_iff₀ (sub_pos.mpr (ab.trans bc))]
  linarith only [left, right]

private theorem bound_le_slope {a b c : ι} {m : ℝ}
    (ab : x a < x b) (bc : x b < x c)
    (left : m ≤ slope x y a b) (right : m ≤ slope x y b c) : m ≤ slope x y a c := by
  unfold slope at *
  rw [le_div_iff₀ (sub_pos.mpr ab)] at left
  rw [le_div_iff₀ (sub_pos.mpr bc)] at right
  rw [le_div_iff₀ (sub_pos.mpr (ab.trans bc))]
  linarith only [left, right]

private theorem left_part {a p c d : ι} (ap : x a < x p) (pc : x p < x c) (cd : x c < x d)
    (first : Cap x y a p c) (edge : Cap x y a c d) : Cap x y a p d := by
  exact slope_le_bound x y pc cd first
    (edge.trans (slope_le_bound x y ap pc le_rfl first))

private theorem right_part {a b p d : ι} (ab : x a < x b) (bp : x b < x p) (pd : x p < x d)
    (edge : Cap x y a b d) (last : Cap x y b p d) : Cap x y a p d := by
  exact bound_le_slope x y ab bp
    ((bound_le_slope x y bp pd last le_rfl).trans edge) last

/-- Two interleaved chords with no mark below them imply the same for the
outer chord. The endpoints in the overlap must be among the tested marks. -/
theorem clear_interleaved {marks : Set ι} {a b c d : ι}
    (ab : x a < x b) (bc : x b < x c) (cd : x c < x d)
    (bm : b ∈ marks) (cm : c ∈ marks)
    (ac : Clear x y marks a c) (bd : Clear x y marks b d) : Clear x y marks a d := by
  have h₁ := ac b bm ab bc
  have h₂ := bd c cm bc cd
  have abd : Cap x y a b d := slope_le_bound x y bc cd h₁ (h₂.trans h₁)
  have acd : Cap x y a c d := bound_le_slope x y ab bc (h₂.trans h₁) h₂
  intro p hp ap pd
  by_cases pc : x p < x c
  · exact left_part x y ap pc cd (ac p hp ap pc) acd
  · have bp : x b < x p := bc.trans_le (le_of_not_gt pc)
    exact right_part x y ab bp pd abd (bd p hp bp pd)

/-- If two chords meet, any mark below their outer chord forces the
common endpoint itself to be strictly below that chord. -/
theorem touching_forces_middle {marks : Set ι} {a b d : ι}
    (uniqueX : Set.InjOn x marks) (bm : b ∈ marks) (ab : x a < x b) (bd : x b < x d)
    (left : Clear x y marks a b) (right : Clear x y marks b d)
    (witness : ¬ Clear x y marks a d) : slope x y a b < slope x y b d := by
  by_contra! cap
  apply witness
  intro p hp ap pd
  rcases lt_trichotomy (x p) (x b) with pb | same | bp
  · exact left_part x y ap pb bd (left p hp ap pb) cap
  · have eq : p = b := uniqueX hp bm same
    simpa [eq, Cap] using cap
  · exact right_part x y ab bp pd cap (right p hp bp pd)

theorem overlapping_witness_impossible {marks : Set ι} {a b c d z : ι}
    (ab : x a < x b) (bc : x b < x c) (cd : x c < x d)
    (bm : b ∈ marks) (cm : c ∈ marks) (zm : z ∈ marks)
    (az : x a < x z) (zd : x z < x d) (cup : slope x y a z < slope x y z d)
    (ac : Clear x y marks a c) (bd : Clear x y marks b d) : False :=
  (not_lt_of_ge (clear_interleaved x y ab bc cd bm cm ac bd z zm az zd)) cup

end Chords

/-- In two successive transitions that each use just three rank steps,
the touching-chord rule fixes all three triples up to translation. -/
theorem tight_three {a₁ a₂ a₃ z₁ z₂ z₃ b₁ b₂ b₃ : ℤ}
    (ordered₁ : a₁ < z₁ ∧ z₁ < b₁) (ordered₂ : a₂ < z₂ ∧ z₂ < b₂)
    (ordered₃ : a₃ < z₃ ∧ z₃ < b₃)
    (drops₁ : a₂ < a₁ ∧ b₂ < b₁ ∧ a₁ - a₂ + (b₁ - b₂) = 3)
    (drops₂ : a₃ < a₂ ∧ b₃ < b₂ ∧ a₂ - a₃ + (b₂ - b₃) = 3)
    (apart₁ : z₂ < a₁ ∨ b₂ < z₁) (apart₂ : z₃ < a₂ ∨ b₃ < z₂)
    (clearOrder : b₃ ≤ a₁) (touch : b₃ = a₁ → b₂ < z₁ ∧ z₃ < a₂) :
    a₂ = a₁ - 1 ∧ a₃ = a₁ - 3 ∧ b₁ = a₁ + 3 ∧ b₂ = a₁ + 1 ∧ b₃ = a₁ ∧
    z₁ = a₁ + 2 ∧ z₂ = a₁ ∧ z₃ = a₁ - 2 := by omega

/-- Two overlapping minimum-cost triples would prescribe different drops
for their common transition. -/
theorem three_steps_not_all_tight {a₂ a₃ base : ℤ}
    (first : a₂ = base - 1 ∧ a₃ = base - 3)
    (second : a₃ = a₂ - 1) : False := by omega

theorem fixed_centers_need_fourteen {inside edges : ℕ}
    (fourWindows : 12 ≤ inside) (twoEnds : inside + 2 ≤ edges) : 14 ≤ edges := by omega

#print axioms clear_interleaved
#print axioms touching_forces_middle
#print axioms overlapping_witness_impossible
#print axioms tight_three
#print axioms three_steps_not_all_tight
#print axioms fixed_centers_need_fourteen

end Erdos107CrossingChords
