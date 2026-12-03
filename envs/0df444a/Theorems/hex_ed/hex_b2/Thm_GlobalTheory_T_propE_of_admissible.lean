-- Prove2me | Theorems.hex_ed.hex_b2.Thm_GlobalTheory_T_propE_of_admissible
-- name    : GlobalTheory.T.propE_of_admissible
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:44:53.307726+00:00
-- url     : https://prove2.me/theorems/edb21e81-5df4-59f0-b8b8-638859f1ba00
-- title:
--   T: prop E of admissible
-- statement:
--   The T construction uses the prop E of admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissibleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissibleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_0c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.propE_of_admissible : ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (N0 : X.Tw → ℕ), adm9 X N0 → adm10 X → PropE X N0 := by sorry
