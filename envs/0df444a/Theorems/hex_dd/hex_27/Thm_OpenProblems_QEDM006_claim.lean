-- Prove2me | Theorems.hex_dd.hex_27.Thm_OpenProblems_QEDM006_claim
-- name    : OpenProblems.QEDM006.claim
-- status  : Open
-- author  : @floration
-- created : 2026-11-28T07:31:44.589321+00:00
-- url     : https://prove2.me/theorems/dd279068-9350-4881-ab8c-e0d56893b353
-- title:
--   Which monodromy groups do Jacobian counterexamples have?
-- statement:
--   For a Keller map $F:\mathbb C^n\to\mathbb C^n$ ($\det JF\in\mathbb C^\times$) of geometric degree $d$, let $\mathrm{Mon}(F)\le S_d$ be the geometric monodromy group (the Galois group of the Galois closure of $\mathbb C(x)/\mathbb C(F)$ acting on the $d$ embeddings of $\mathbb C(x)$ over $\mathbb C(F)$). It is transitive, and by Campbell's theorem it is regular only if $d=1$. Let $\mathcal M$ be the set of transitive groups (up to permutation isomorphism) arising as $\mathrm{Mon}(F)$ for non-invertible Keller maps in some dimension; $\mathcal M$ contains $S_d$, $A_d$ (e.g. $d=6,12$ and the families of Kistner-Shaska 2608.02863) and imprimitive wreath-type groups (Fonollosa 2609.33491), and is closed under direct products in product action ($F\times G$). Claim: there exist $n$, a non-invertible Keller map $F:\mathbb C^n\to\mathbb C^n$ and a primitive group $H\le S_d$ with $A_d\not\le H$ such that $\mathrm{Mon}(F)$ is permutation-isomorphic to $H$ (necessarily $d\ge5$; candidates: $\mathrm{AGL}(1,p)$ for a prime $p\ge5$, $\mathrm{PSL}(2,7)$ on 7 points). Prove or disprove; a disproof means every primitive member of $\mathcal M$ is alternating or symmetric. Further questions (not part of the formal claim): is $\mathcal M$ exactly the set of non-regular transitive groups? (A disproof of the Claim answers this negatively.) Suggested first benchmark: realise $\mathrm{AGL}(1,5)$ in its action on 5 points.
-- source:
--   QED open problem QED-M006, https://floration.github.io/QED/#QED-M006

import Mathlib
import Definitions.hex_0e.hex_8b.Def_QED_M006

namespace OpenProblems.QEDM006
theorem claim : Claim := by sorry
end OpenProblems.QEDM006
