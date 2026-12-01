# Thirteen switches and a convex heptagon

Research note for Erdős problem 107, contributed by [jojo259](https://github.com/jojo259) with Codex. December 1, 2026.

## Statement

Let six planar points $h_0,\ldots,h_5$ and a finite set $Y$ lie on opposite sides of a line, with all points in general position. From every point of $Y$ the six points occur in that same clockwise angular order. At each $h_i$, suppose five points of $Y$ form a convex hexagon with $h_i$.

Call a pair of points of $Y$ *switched* if its angular order differs at two of the six viewers. **If at most thirteen pairs switch and two points of $Y$ together meet every switched pair, some seven points of $\{h_0,\ldots,h_5\}\cup Y$ are in convex position.**

This applies to a class of separated $17+16$ configurations in the 33-point problem. The number of points of $Y$ in the theorem is arbitrary. The unrestricted 33-point implication and the all-size conjecture remain open. The accompanying Lean file checks determinant, chord, and rank lemmas. The argument assembling them into this conditional theorem is given below. [Left to Solve target](https://lefttosolve.com/p/Erdos107.erdos_107)

## Angular facts

Order the marks counterclockwise from each viewer in the open half-plane given by the separator. A rooted hexagon has five marks in this order with all ordered triples positively oriented. Call the five marks a witness. A projective chart based at the viewer makes angular order horizontal and positive consecutive turns equivalent to increasing slopes. A five-cup which keeps its order at two viewers joins both into a heptagon. Indeed each four-set with three marks and one viewer is convex by the cup condition. For a four-set with two of each, the two same-side pair lines support their respective pairs, since the viewers have a common order from every mark and the marks have a common order at these viewers. Convexity of all four-subsets implies convex position.

Each comparison changes at most once along the viewer path, since the ordered rays from a mark to the viewers lie in one open half-turn. Number the gap $h_{i-1}h_i$ by $i$. At a tie the angular comparison reverses from farther-then-nearer to nearer-then-farther. To check the direction, place the viewers to the left of a vertical separator. The slope from a fixed mark to the viewers decreases along their clockwise order. At a tie the mark of smaller horizontal coordinate is nearer. In the chart $(t,s)=(y/x,1/x)$ based at the tie the nearer mark is higher. Thus a mark before the tied ray makes a positive turn with the pair in its before order. A mark after the ray makes a negative one.

At a later viewer, if the order of a rooted positive tuple changes, its last pair reverses. Indeed for a positive triple $a,b,c$ in the original order, reversal of $a,b$ forces reversal of $a,c$ and $b,c$. This is the determinant identity
$$
[a,b,c][a,h_i,h_k]-[a,b,h_i][a,c,h_k]+[a,b,h_k][a,c,h_i]=0
$$
and the same identity with pivot $c$, using the clockwise viewer order. Thus a descent propagates to the end. Reflection and reversal give the first-pair test at an earlier viewer. In a drawing avoiding seven, every interior witness must use a switched incoming first pair and a disjoint switched outgoing last pair.

On a segment with triangle-free switch graph each mark moves only left or only right relative to the marks it crosses. Crossing an initially earlier and an initially later mark would force those two marks also to cross. A right mover selected in a witness's incoming pair must be in its first active gap. Otherwise write the witness as $a,v,z,\ldots$, with $v$ the right mover, and take an earlier partner $w$. The tie with $w$ has $z$ after $v$, giving $[w,v,z]>0$. The suffix starting at $v$ keeps its order across the current gap because an inversion there would force a switched triangle with $a$ by the earlier-viewer determinant rule. The tuple $w,v,z,\ldots$ stays in order across this gap and gives seven. By reversal a right mover selected in an outgoing pair must be in its last active gap.

## Fixed order of the two cover marks

Write the marks as $u<v$ and call the other marks leaves. The leaf order is fixed. On any fixed-order segment with $t\ge2$ interior viewers both cover marks move left. The two disjoint end pairs at every interior viewer use the lower mark on entry and the higher on exit. Neither can be a right mover selected twice in that role. Interior witnesses therefore have form
$$
(u,a_i,z_i,b_i,v),\qquad a_i<z_i<b_i .
$$
Both the $a_i$ and the $b_i$ decrease with $i$. Leaf $a_i$ crosses $u$ on entry, and $b_i$ crosses $v$ on exit.

A four-cup of leaves ending at $b_i$ is impossible. Appending $v$ gives a positive five-cup in the same order at the segment's first two viewers, by the tie with $b_i$. A four-cup starting at $a_i$ likewise joins $u$ and the last two viewers. For $i<j$, every leaf strictly between $a_i$ and $b_j$ must lie above the chord $a_ib_j$ in the angular chart. A leaf below gives a positive triple which joins $u,v$ at both viewers, using the two ties to supply the outer positive turns.

**Spacing.** For $i<j$, either $z_j<a_i$ or $b_j<z_i$. Write $f$ for the secant through $a_i,z_i$ and $g$ for the secant through $z_j,b_j$. At $a_j$, the positive triple at $j$ and the exclusion of a four-cup ending at $b_i$ give $g<y<f$. At $b_i$ they give $f<y<g$, using the exclusion of a four-cup starting at $a_j$. Thus $g-f$ is strictly increasing. If $a_i\le z_j$ and $z_i\le b_j$, the chord test gives $f(a_i)\le g(a_i)$ and $g(b_j)\le f(b_j)$, allowing equality when two labels coincide. Since $a_i<b_j$ this is impossible. Consequently each transition between consecutive viewers skips at least one leaf in one of the two lists of selected partners. Their closed rank spans account for at least $3t-1$ switches.

**Overlapping chords.** For $i<j<k$ one has $b_k\le a_i$. Otherwise $a_j<a_i<b_k<b_j$. The two chords $a_jb_k$ and $a_ib_j$ each have every intervening leaf above them. For any $A<B<C<D$ with this property on $AC,BD$, the consecutive negative turns $ABC,BCD$ put $B,C$ above $AD$. Comparing $AC$ or $BD$ with $AD$ then puts every intervening point above $AD$. This contradicts the positive triple at $j$. When $b_k=a_i$, the two chords touch. Their common endpoint must itself lie below $a_jb_j$, since otherwise their union would again put all leaves above that chord. It supplies another possible middle mark for witness $j$, giving $b_j<z_i$ and $z_k<a_j$ by spacing.

Count the two rank drops at each transition. If two consecutive transitions each have total drop three, the only possible leaf triples, up to translation, are
$$
(p,p+2,p+3),\quad(p-1,p,p+1),\quad(p-3,p-2,p).
$$
This follows by taking the two positive drops on each transition with sum three, imposing spacing and $b_{i+2}\le a_i$, and using both touching inequalities when equality holds. The accompanying theorem `tight_three` verifies the integer implication. Three transitions cannot all have total drop three since their shared transition would require lower-partner drops both one and two. With four interior witnesses at least twelve switches therefore lie in the closed spans of their selected partners.

There must also be an upper-mark crossing in gap 1 above $b_1$. If the initial witness ends at $v$, it supplies one. If it ends at $u$, its penultimate leaf $L$ satisfies $L>a_2\ge b_4$. Initially below $v$, it must cross $v$ because $v$ later passes $b_4$. Its selection in the initial outgoing pair makes gap 1 its last active gap. At the other end there is a lower-mark crossing below $a_4$ in gap 5. In particular, if the final witness starts at $v$, its next leaf $R$ satisfies $R<b_3\le a_1$. It must cross $u$ and its first active gap is gap 5. These two switches outside the spans raise the bound to fourteen.

## When the cover marks exchange places

Call the order immediately before the exchange $u<v$, and afterward $v<u$. Let $d_-,d_+$ count the leaves between the centers at the two sides. With $o$ the number of leaves going from outside both on one side to outside both on the other, the gap costs exactly $1+d_-+d_++2o$. A leaf between at both ends changes both comparisons.

At an interior exchange the before-witness uses $v$ in its last pair and the after-witness uses $v$ in its first. Each contributes one middle leaf strictly between the centers. Each selected partner of $v$ contributes one more charge, either from lying between on that side or from crossing from outside both to outside both. Even a repeated external partner pays both charges. If $u$ is first before or last after, its distinct partner adds one intervening leaf on that side. The analogous one-sided count holds at an end. These observations give the following minima, reversing the sweep and reflecting for gaps 4 and 5.

| Exchange | Before | Exchange gap | After |
| --- | ---: | ---: | ---: |
| Gap 1 | 0 | 4 | 9 |
| Gap 2 | 1 | 6 | 6 |
| Gap 3 | 3 | 7 | 3 |

For gaps 1 and 2 the fixed-order suffix has at least two interior viewers, so both centers move left. Its initial witness is interior in the full sweep. It ends at the higher mark $u$, giving the extra intervening leaf in the exchange and one extra upper-mark crossing before its suffix span. For gap 3 the lower mark $u$ was selected on entry in both first gaps, hence moves left there. As higher mark after the exchange it is selected on exit in both last gaps, hence moves left there also. Thus $u$ is first before and last after the exchange. The other four gaps have six distinct prescribed changes.

It suffices to exclude equality in each row.

1. **Gap 1.** The three-interior-viewer suffix has eight changes within its spans and one upper-mark change in its first gap. Its two transitions are tight, giving $b_2=a_1+1$. Its lower mark has no last-gap crossing. The final witness must begin at its higher mark with next leaf $R<b_2$. If $R\le a_1$, it also crossed the lower mark before the last gap, contrary to the first-active-gap rule. There is no integer $a_1<R<a_1+1$.
2. **Gap 2.** The two-interior-viewer suffix has five changes in its spans and a single extra upper-mark crossing in its first gap. Set $p=a_1$ on this suffix. Initially its two leaf cuts are $p,b_1+1$. Their difference is at least three. It is at most three because the exchange's six changes include the cover pair and at least two before-side charges beyond $d_+$. Thus $b_1=p+2$. The after-witness starts at its lower mark. An external initial partner would bring the cost to at least $1+1+3+2=7$. Its higher mark is last. Its three leaves are precisely $p+1,p+2,p+3$. The next witness uses $p,p+1,p+2$. Together they form a four-cup starting at $p$, which joins the lower mark at the last two viewers.
3. **Gap 3.** Each side has two specified leaves between the centers besides the selected partner of $v$. With seven changes an external selected partner is possible only if both sides use the very same external leaf. The order of that leaf and $u,v$ reverses completely, contradicting the positive triangle in both witnesses. Thus each has three intervening leaves and there is no outside-to-outside crossing. Their intervals share no leaf, since $u,\text{leaf},v$ would reverse between positive witnesses. They are consecutive with no gap. Translating the interval up three ranks leaves $v$ at the same leaf cut despite its selected switch. Hence it translates down three ranks. Write the before interval as $p+1,p+2,p+3$. The after interval is $p-2,p-1,p$, and $u$ has leaf cut $p$ on both sides. At $h_1$ its incoming pair is $u,p+2$ since it moves left once in each of gaps 1 and 2. The mark $v$ crosses one leaf in gap 2 to finish at cut $p+3$. A right move would leave no room at $h_1$ between $p+2$ and the outgoing pair starting at $v$. It moves left, so the leaf triple at $h_1$ is $p+2,p+3,p+4$. Together with $p+1,p+2,p+3$ at $h_2$ this gives a four-cup starting at $p+1$. Prepend $u$, which crosses $p+1$ in gap 2 and stays below it at the last two viewers.

This proves the stated thirteen-switch case.

## A consequence with any number of switching partners

The chord test only needs a rightward crossing of $a$ in gap $e$, a rightward crossing of $b$ in gap $f\ge e+2$, and a stable triple $a<z<b$ from the first tie to the second. Its two partners and the intervening viewers $h_e,h_{f-1}$ would extend a positive triple to seven. In any triangle-free sweep, fix an interior witness $(u,a,z,b,v)$ at $h_j$. Within $(a,b)$ there cannot be right movers $x<y$ such that $x$ switches strictly before the incoming gap and $y$ strictly after the outgoing gap. Indeed $a,x,y,b$ retain their order. Use the overlapping chords $ay,xb$ at $h_j$. The mark $z$ retains its order with $a,b$ by the signed-triple rule and triangle-freeness. If $z$ moves left and is after $x$ at $h_j$, it was after $x$ back at the earlier tie. If before $y$ at $h_j$, it stays before $y$ through the later tie. A right-moving or stationary $z$ satisfies the same tests directly. The chord comparison would put $z$ above $ab$, contradicting its witness. This restriction applies even with more than two cover marks.

The Lean supplement uses Mathlib with Lean 4.33.1 and can be checked in the pinned formal-conjectures environment with `lake env lean FacingHeptagons.lean`. Its axiom reports cover the supporting declarations, including `first_pair_from_orientation`, `clear_interleaved`, `touching_forces_middle`, and `tight_three`.
