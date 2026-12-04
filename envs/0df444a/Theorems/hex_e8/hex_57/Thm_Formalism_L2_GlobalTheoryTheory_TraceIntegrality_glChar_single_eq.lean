-- Prove2me | Theorems.hex_e8.hex_57.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_glChar_single_eq
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.glChar_single_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:53:47.698921+00:00
-- url     : https://prove2.me/theorems/e8571f2e-ff38-54a3-bd3e-83f08ca95c16
-- title:
--   Trace Integrality: gl Char single eq
-- statement:
--   The Trace Integrality construction uses the gl Char single eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L48-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PDetAll.lean#L48-L68

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col
variable (K : Type) [Field K] [CharZero K] {n : ℕ} (χ : GL (Fin n) K →* K)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.glChar_single_eq (a b : Fin n) (t : Kˣ) :
    χ (brpDiag K (Pi.mulSingle a t)) = χ (brpDiag K (Pi.mulSingle b t)) := by sorry
