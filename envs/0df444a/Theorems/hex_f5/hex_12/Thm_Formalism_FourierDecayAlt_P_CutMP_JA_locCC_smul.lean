-- Prove2me | Theorems.hex_f5.hex_12.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_locCC_smul
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.locCC_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:44:11.190145+00:00
-- url     : https://prove2.me/theorems/f512d7d0-a3bd-5e5c-b544-2546bbd32bf6
-- title:
--   JA: loc CC smul
-- statement:
--   The JA construction uses the loc CC smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocAlg.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJALocAlg.lean#L45-L52

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_38.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnBesselFold
import Definitions.hex_59.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.CutMP.JA.locCC_smul {S : C.HidaSetting E Wp Wq} {T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v))}
    {v : Fin S.f} {A Bg : ℝ} (c : ℂ) {J : GFn S v} (hJ : LocCC S T v A Bg J) : LocCC S T v A Bg (c • J) := by sorry
