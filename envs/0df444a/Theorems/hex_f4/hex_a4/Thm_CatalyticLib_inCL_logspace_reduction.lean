-- Prove2me | Theorems.hex_f4.hex_a4.Thm_CatalyticLib_inCL_logspace_reduction
-- name    : CatalyticLib.inCL_logspace_reduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T16:42:02.67417+00:00
-- url     : https://prove2.me/theorems/f4a4e365-b23f-53a3-b26c-622113b7be88
-- title:
--   Catalytic logspace is closed under logspace many-one reductions
-- statement:
--   Let $D$ and $D'$ be sets of inputs, let $\mathrm{Rel}$ be a relation between inputs and outputs, and let $f$ be a logspace-computable function with $f(x)\in D$ for every $x\in D'$. If the problem $(D,\mathrm{Rel})$ is in catalytic logspace, then so is the problem $(D',\mathrm{Rel}')$ with $\mathrm{Rel}'(x,o)=\mathrm{Rel}(f(x),o)$.
--
--   Here a problem $(D,\mathrm{Rel})$ is in catalytic logspace, in the sense of the platform's catalytic matching development, when there are one machine $M$, a constant $C\ge1$ and a polynomial $p$ with natural coefficients such that for every $x\in D$ and every catalytic tape $\tau$ of length $p(|x|)$, the machine halts, restores $\tau$, outputs some $o$ with $\mathrm{Rel}(x,o)$, and keeps its work head on the first $C\,\ell(|x|)$ cells, where $\ell(n)=\lfloor\log_2(n+2)\rfloor+1$.
--
--   This is the standard closure of the class $\mathsf{CL}$ under logspace reductions: the reduced machine recomputes each symbol of $f(x)$ on demand and runs the machine for $(D,\mathrm{Rel})$ on a prefix of its catalytic tape.
--
--   **Formalization Note** The catalytic tape of the new machine has length $p'(|x|)$ for a polynomial $p'$ with $p'(|x|)\ge p(|f(x)|)$; the machine uses the prefix of length $p(|f(x)|)$. Nothing is claimed on inputs outside $D'$.
-- source:
--   H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874, Section 2 (definitions of CL and CLP) and the standard closure of logspace classes under logspace many-one reductions (composition by recomputation)

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_1c.Def_CatalyticNC2_Uniform
import Definitions.hex_46.hex_c7.Def_CatalyticNC2_Virtual
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction

namespace CatalyticLib

theorem inCL_logspace_reduction (D D' : List Bool → Prop)
    (Rel : List Bool → List Bool → Prop) (f : List Bool → List Bool)
    (hf : LogspaceComputable f) (hD : ∀ x, D' x → D (f x))
    (hB : CatalyticMatching.General.InCL D Rel) :
    CatalyticMatching.General.InCL D' (fun x out => Rel (f x) out) := by sorry

end CatalyticLib
