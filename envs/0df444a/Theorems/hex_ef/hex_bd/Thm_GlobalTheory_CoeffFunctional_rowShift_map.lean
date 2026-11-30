-- Prove2me | Theorems.hex_ef.hex_bd.Thm_GlobalTheory_CoeffFunctional_rowShift_map
-- name    : GlobalTheory.CoeffFunctional.rowShift_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T11:14:59.583844+00:00
-- url     : https://prove2.me/theorems/efbd6542-a931-46a2-accd-49e537920b43
-- title:
--   Coeff Functional: row Shift map
-- statement:
--   The Coeff Functional construction uses the row Shift map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/MemHHaOfCoeffFunctional.lean#L69-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/MemHHaOfCoeffFunctional.lean#L69-L79

import Mathlib
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_98.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MemHHaOfCoeffFunctional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj NumberField
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoeffFunctional
open MvPolynomial
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
variable {T : Type} (r : T → ℕ) (n : ℕ)

theorem GlobalTheory.CoeffFunctional.rowShift_map (s : T) (i i' : Fin (r s)) (t : K) (A : MvPolynomial (Letter T r n) K) :
    rowShift r n L s i i' (algebraMap K L t) (MvPolynomial.map (algebraMap K L) A) =
      MvPolynomial.map (algebraMap K L) (rowShift r n K s i i' t A) := by sorry
