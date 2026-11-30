-- Prove2me | Theorems.hex_f8.hex_5d.Thm_PIW_MassDataColumns_hEmb_mulVec_frame
-- name    : PIW.MassDataColumns.hEmb_mulVec_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:33.186389+00:00
-- url     : https://prove2.me/theorems/f85d0efd-a25b-42b8-abd2-d318ff835cb7
-- title:
--   Mass Data Columns: h Emb mul Vec frame
-- statement:
--   The Mass Data Columns construction uses the h Emb mul Vec frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/SecondProjMulVecZero.lean#L138-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/SecondProjMulVecZero.lean#L138-L145

import Definitions.hex_f9.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_InGMulInt
import Definitions.hex_3a.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_SecondProjMulVecZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain Formalism.FourierDecayAlt.S3 MassDataIdxSteps MassDataIdxStIm MassDataIdxSpl
open scoped Matrix TensorProduct
variable {D : D7}
variable (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (Q : GL (Idx D.R.rS D.R.k) (FpX X p))

theorem PIW.MassDataColumns.hEmb_mulVec_frame {A : Type} [CommRing A] {r k : ℕ} (M : Matrix (Fin k) (Fin k) A) (w : Idx r k → A)
    (s : Idx r k) (hs : ¬ IsW s) : (hEmb r M *ᵥ w) s = w s := by sorry
