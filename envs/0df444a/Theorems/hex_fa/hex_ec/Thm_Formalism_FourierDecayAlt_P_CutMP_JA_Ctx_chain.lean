-- Prove2me | Theorems.hex_fa.hex_ec.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_Ctx_chain
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.Ctx.chain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:06:18.930809+00:00
-- url     : https://prove2.me/theorems/faeccf40-c545-5644-b16c-c8a5a6f4c5ae
-- title:
--   Ctx: chain
-- statement:
--   The Ctx construction uses the chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAAsm.lean#L683-L724
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAAsm.lean#L683-L724

import Definitions.hex_a0.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQ
import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
import Definitions.hex_6a.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAsm
import Theorems.hex_70.hex_db.Thm_Formalism_FourierDecayAlt_P_C2x4_chain
import Theorems.hex_00.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_chain
import Theorems.hex_1c.hex_38.Thm_PI_UnitaryCorollaryDerivatives_CRH_chain
import Theorems.hex_2f.hex_3a.Thm_PI_UnitaryGroupMassFormula_QmMove_chain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]
variable {S : C.HidaSetting E Wp Wq} {T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v))} {v : Fin S.f}
variable {e : M.Ty (D.parOf S v) → ℂ → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {Bg Dh Oh : ℝ}
variable {L : R.LevelData (MA.A (D.parOf S v) (MA.DQ (D.parOf S v))) (D.parOf S v).r}
open Formalism.FourierDecayAlt.P.CutMP.JA.Ctx
variable (c : Ctx S T v e)

theorem Formalism.FourierDecayAlt.P.CutMP.JA.Ctx.chain {ε : ℝ} (hε : 0 < ε) : ∀ (l : List (OpT S v)), (∀ Θ ∈ l, Good S T v c.Bg c.Dh c.Oh Θ) →
    ∀ (A₁ A₂ : ℝ) (K J₂ : GFn S v), LocCC S T v A₁ c.Bg K → K ∈ smoothFormsPositiveCone S T v → Van S T v ε K →
      LocCC S T v A₂ c.Bg J₂ → J₂ ∈ smoothFormsPositiveCone S T v →
      c.Top ≤ A₁ - heavy S T v c.Bg l * c.Ch → c.Tga ≤ A₁ - heavy S T v c.Bg l * c.Ch →
      c.Top ≤ A₂ - heavy S T v c.Bg l * c.Ch → c.Tga ≤ A₂ - heavy S T v c.Bg l * c.Ch →
      MA.ipA (D.parOf S v) (trJ S T v e (applyL S v l K)) (trJ S T v e J₂) =
        MA.ipA (D.parOf S v) (trJ S T v e K) (trJ S T v e (adjL S v l J₂)) := by sorry
