-- Prove2me | Theorems.hex_ff.hex_49.Thm_CatalyticLib_inCLP_mono
-- name    : CatalyticLib.inCLP_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T16:43:49.521001+00:00
-- url     : https://prove2.me/theorems/ff494a18-f73e-5818-9308-576f47c88c69
-- title:
--   Polynomial-time catalytic logspace is monotone in the domain and the relation
-- statement:
--   Let $(D,\mathrm{Rel})$ be a problem in polynomial-time catalytic logspace, in the sense of the platform's catalytic matching development. Let $D'\subseteq D$ and let $\mathrm{Rel}'$ be a relation with $\mathrm{Rel}(x,o)\Rightarrow\mathrm{Rel}'(x,o)$ for every $x\in D'$. Then $(D',\mathrm{Rel}')$ is in polynomial-time catalytic logspace.
-- source:
--   H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, Computing with a full memory: catalytic space, STOC 2014, https://doi.org/10.1145/2591796.2591874, Section 2 (definitions of CL and CLP) and the standard closure of logspace classes under logspace many-one reductions (composition by recomputation)

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction

namespace CatalyticLib

/-- Polynomial-time catalytic logspace is monotone: shrinking the domain or enlarging the
relation on the domain keeps a problem in the class. -/
theorem inCLP_mono (D D' : List Bool → Prop) (Rel Rel' : List Bool → List Bool → Prop)
    (hD : ∀ x, D' x → D x) (hRel : ∀ x, D' x → ∀ out, Rel x out → Rel' x out)
    (h : CatalyticMatching.General.InCLP D Rel) :
    CatalyticMatching.General.InCLP D' Rel'
 := by sorry

end CatalyticLib
