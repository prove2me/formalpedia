-- Prove2me | Theorems.hex_e5.hex_5c.Thm_UpperTheory_V_Hi_GlAx_mem_low
-- name    : UpperTheory.V.Hi.GlAx.mem_low
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:28:07.69109+00:00
-- url     : https://prove2.me/theorems/e55ccd56-a92c-476a-8dee-55ed96b80306
-- title:
--   Gl Ax: mem low
-- statement:
--   The Gl Ax construction uses the mem low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IndexNeZero.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/IndexNeZero.lean#L8-L12

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.GlAx

theorem UpperTheory.V.Hi.GlAx.mem_low {R : Type} [CommRing R] {n : ℕ} {y : GL (Fin n) R} :
    y ∈ (unipB R (Fin n)).comap (GlobalTheory.CuspRep.invT n R) ↔
      (∀ i j, i < j → (y : Matrix (Fin n) (Fin n) R) i j = 0) ∧ ∀ i, (y : Matrix (Fin n) (Fin n) R) i i = 1 := by sorry
