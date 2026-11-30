-- Prove2me | Theorems.hex_f1.hex_14.Thm_GlobalTheory_BrauerNesbittMatrix_colRep_asAlgebraHom
-- name    : GlobalTheory.BrauerNesbittMatrix.colRep_asAlgebraHom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:22:32.825252+00:00
-- url     : https://prove2.me/theorems/f11425b1-0ad3-41ec-925b-201542ad96e2
-- title:
--   Brauer Nesbitt Matrix: col Rep as Algebra Hom
-- statement:
--   The Brauer Nesbitt Matrix construction uses the col Rep as Algebra Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BrauerNesbittSemisimpleMatrixRepresentations.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BrauerNesbittSemisimpleMatrixRepresentations.lean#L15-L27

import Mathlib
import Definitions.hex_ec.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittExistsEquivOfCharpolyEqBindersStatement
import Definitions.hex_dd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyMonoidAlgebraLiftEqOfCharpolyEqStatement
import Definitions.hex_69.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittSemisimpleMatrixRepresentations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.BrauerNesbittMatrix

theorem GlobalTheory.BrauerNesbittMatrix.colRep_asAlgebraHom {k G : Type} [Field k] [Monoid G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) k)
    (a : MonoidAlgebra k G) :
    (colRep ρ).asAlgebraHom a = Matrix.toLin' (MonoidAlgebra.lift k (Matrix (Fin n) (Fin n) k) G ρ a) := by sorry
