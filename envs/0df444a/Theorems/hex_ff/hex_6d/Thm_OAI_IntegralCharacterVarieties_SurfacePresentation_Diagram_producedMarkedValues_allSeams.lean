-- Prove2me | Theorems.hex_ff.hex_6d.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_producedMarkedValues_allSeams
-- name    : OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T16:15:56.601758+00:00
-- url     : https://prove2.me/theorems/ff6d3047-6864-537d-b3d2-f0f1e81f1aaf
-- title:
--   Cutting a positive-genus facet along a maximal-rank seam: the produced marked values satisfy every seam equation of the produced marked diagram
-- statement:
--   The setting is OpenAI's encoding of local systems on surface diagrams (bundles `Def_OAICharVarSeams000` to `Def_OAICharVarSeams010`). A diagram $D$ has facets $F$ (each with a rank, a genus and boundary circles), seams $S$ (each with a parent side and $n_s$ ordered child sides, the parent rank being the sum of the child ranks) and finitely many vertices $V$ (continuations, interchanges and splittings) that wire the seam ends together. Over a commutative ring $R$ with puncture data $P$ (finitely many prescribed units of $R$ per facet), a solution over an $R$-algebra $K$ assigns an invertible matrix over $K$ to every side, to the two frames of every seam and to the handle generators of every facet, subject to the surface relation of each facet (product of handle commutators times boundary words equals the inverse product of its puncture scalars), the seam relation of each seam and the vertex relations. The seam relation of a seam $s$ says that the parent transport times the first frame and the second frame times the block-diagonal matrix of inverse child transports define the same *framed flag* for the grading of coordinates by child block: they span the same partial flag, and induce the same maps on its graded pieces (`SameFramedFlag`).
--
--   The statement fixes such a diagram $D$ with finitely many vertices, a seam $q$, a field $K$ that is an $R$-algebra, and a solution $x$ of $(D,P)$ over $K$, and assumes: $D$ is proper (every facet has positive rank and every seam at least two children); the parent facet $p_q$ of $q$ has maximal rank among all facets; $p_q$ has positive genus. It also takes a boundary circle $b_0$ of $p_q$ and a position $i_0$ on it, with no hypothesis linking them to $q$. From these data OpenAI's construction (`producedMarkedDiagram`, `producedMarkedValues`) gauges $x$ around the boundary circles of $p_q$, uses the last handle pair of $p_q$ and the circle $b_0$ cut at $i_0$ to form new transports, chooses a band (`producedCutBand`) identifying the two flags at $q$, and builds a new diagram $C$: $D$ with the seam $q$ cut and a band of lower-rank strips and its mirror inserted, $p_q$ losing one handle, together with an assignment $v$ of invertible matrices to the generators of $C$.
--
--   The statement asserts that $v$ satisfies the seam relation of $C$ at every seam of $C$: the old seams, the internal junctions of the inserted bands and the two new short ends alike (`ProducedMarkedSeamEquations`). It does not assert the surface or vertex relations of $C$, so it does not by itself say that $v$ is a solution of $C$.
--
--   Formalization note. Several objects in the construction are fixed by choices that the definitions do not pin down: the band is OpenAI's `opaque` constant `cutGeneratorWitness`, declared with an implementation (`identifiedBand`) that cannot be unfolded, so only the properties in its type are visible, and the atomic band chain, the enumerations of atoms and the block layout of each seam (a bijection between the coordinates and the disjoint union of the child blocks, not stated to be the concatenation order) come from classical choice. The assertion is about these particular choices.
--
--   In the paper, the scope note for family 027 calls this "a supporting compatibility result for its marked-surface construction". The nearest step of the paper is the proof of Proposition 5.1, §5.2 "Cutting the maximal-rank facets to disks" (pp. 12–13), where bands around arcs in the rank-$n$ facets are removed and replaced by lower-rank strips and, conversely, "transport the two endpoint flags of an old solution into a band. Their intersection ranks specify one of finitely many arrays; a simultaneous splitting gives its two-flag sequences and all the strips, matched by the old band transport. This produces a cut solution reconstructing the old one." The Lean result is the seam-equation part of that converse, for one cut through a handle of the maximal-rank facet. The paper's main theorem (potential integral density of $\mathrm{SL}_r$ character varieties of curves) is not part of this statement.
--
--   Source: OpenAI's openai/math, result family 027 ("Potential integral density on curve character varieties"), comparator challenge `lean/ComparatorChallenges/CharacterVarietiesAllSeamsSupport.lean` at commit 3344da5 (the same text as in release 7ef5c0c), published here verbatim; it elaborates to the same statement as in a port of OpenAI's modules, up to the names of Lean's auxiliary proof lemmas. The accompanying preprint is OpenAI, "Integral points on character varieties of curves" (September 25, 2026), [PDF](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf).
-- source:
--   OpenAI, "Integral points on character varieties of curves" (preprint, September 25, 2026), https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf, Section 5.2, pp. 12-13 (proof of Proposition 5.1); openai/math (https://github.com/openai/math), result family 027, comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CharacterVarietiesAllSeamsSupport.lean, Apache License 2.0

import Definitions.hex_28.hex_e9.Def_OAICharVarSeams009

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport
variable {F S V R K : Type} {arity : S → ℕ} [CommRing R] [Field K] [Algebra R K]
    (D : Diagram F S V arity) (q : S) [Finite V]
    (hproper : D.Proper) (hmax : ∀ f, D.rank f ≤ D.rank (D.ports.facet ⟨q,none⟩))
    (hg : 0 < D.genus (D.bandCutParent q))
    (P : D.Punctures R) (x : D.Solution P K)
    (b0 : Fin (D.boundaryCount (D.bandCutParent q)))
    (i0 : Fin (D.boundaryLength (D.bandCutParent q) b0))

theorem producedMarkedValues_allSeams :
    D.ProducedMarkedSeamEquations q hproper hmax hg P x b0 i0 := by
  sorry

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end


end OAI
