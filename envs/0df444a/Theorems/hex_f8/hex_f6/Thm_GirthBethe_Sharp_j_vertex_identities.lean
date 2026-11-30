-- Prove2me | Theorems.hex_f8.hex_f6.Thm_GirthBethe_Sharp_j_vertex_identities
-- name    : GirthBethe.Sharp.j_vertex_identities
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:14:37.139415+00:00
-- url     : https://prove2.me/theorems/f8f6799c-5c88-564a-bd44-5917f184c5d3
-- title:
--   Equation (4.1): $J_v^+=H(p_v)-\mathbb E\,H(p_v^{X_\star})$, $J_v^-=H_c(p_v)-\mathbb E\,H_c(p_v^{X_\star})$
-- statement:
--   Let $G=(L\sqcup R,E)$ be a finite bipartite graph, $\mu$ a probability distribution on its perfect matchings, $\star\in L$, and $v$ a vertex. With $J_e^{\pm}$ the edge weights of Definition 4.1 (that is, $J_e^+=p_e\,\mathrm{KL}(\mathcal L(X_\star\mid E_e=1)\,\|\,\mathcal L(X_\star))$ and $J_e^-=(1-p_e)\,\mathrm{KL}(\mathcal L(X_\star\mid E_e=0)\,\|\,\mathcal L(X_\star))$) and $J_v^{\pm}=\sum_{e\ni v}J_e^{\pm}$,
--
--   $$J_v^+=H(p_v)-\mathbb E_{X_\star}H\big(p_v^{X_\star}\big),\qquad J_v^-=H_c(p_v)-\mathbb E_{X_\star}H_c\big(p_v^{X_\star}\big).$$
--
--   These identities follow from Bayes' rule and convert the information-flow weights into changes of the local entropy functionals; they are used in Lemma 4.2 and in the proof of Proposition 3.4.
-- source:
--   Dong–Jain, Optimal girth-dependent bounds for the Bethe approximation of the permanent, STOC 2027 submission #705, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/705.pdf, p. 11, Definition 4.1 and equation (4.1)

import Mathlib
import Definitions.hex_93.hex_6b.Def_GirthBethe_Sharp_MatchingLaw

open Finset
namespace GirthBethe.Sharp

/-- Equation (4.1): `J_v^+ = H(p_v) - E_{X_⋆} H(p_v^{X_⋆})` and `J_v^- = Hc(p_v) - E_{X_⋆} Hc(p_v^{X_⋆})`. -/
theorem j_vertex_identities {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R)) (μ : PerfMatching E → ℝ) (hμ : μ ∈ stdSimplex ℝ (PerfMatching E))
    (star : L) (v : L ⊕ R) :
    jPlusV μ star v = shannon (localVec (edgeMarg μ) v) -
        ∑ w, law μ (matchX star) w * shannon (localVec (condMarg μ star w) v) ∧
      jMinusV μ star v = compEntropy (localVec (edgeMarg μ) v) -
        ∑ w, law μ (matchX star) w * compEntropy (localVec (condMarg μ star w) v) := by sorry

end GirthBethe.Sharp
