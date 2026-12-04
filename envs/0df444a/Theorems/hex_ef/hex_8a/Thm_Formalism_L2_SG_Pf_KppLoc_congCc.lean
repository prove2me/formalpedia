-- Prove2me | Theorems.hex_ef.hex_8a.Thm_Formalism_L2_SG_Pf_KppLoc_congCc
-- name    : Formalism.L2.SG.Pf.KppLoc.congCc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:34:33.387873+00:00
-- url     : https://prove2.me/theorems/ef8afd21-d9a6-5aff-b7ce-3bd0a0f83416
-- title:
--   Kpp Loc: cong Cc
-- statement:
--   The Kpp Loc construction uses the cong Cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppLocC.lean#L86-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppLocC.lean#L86-L115

import Mathlib
import Definitions.hex_83.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLocS
import Definitions.hex_3e.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLocC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Finset
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppLoc
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.KppFrameW Formalism.L2.SG.Pf.KppIdx
  Formalism.L2.SG.Pf.AllRowsKpp Formalism.MainNotions.ArithmeticCylinders
variable {D : D7} (X : HidaSetting D)
variable {w : HeightOneSpectrum (𝓞 X.B.I.E)} {p : ℕ}

theorem Formalism.L2.SG.Pf.KppLoc.congCc (ob : Bool) (hsew : sg X.B.I X.ew - (if ob then 0 else 1) ∈ Wq X.B.I w) {x : X.B.I.Gf}
    (hx : x ∈ X.B.I.Kset) {N' : Matrix (Fin D.R.r) (Fin D.R.r) (ZMod p)}
    (hN' : ∀ i j, CongW (w := w) p (hhat X.B.I (frd X ob i) (X.B.I.fmat x⁻¹ *ᵥ fr X ob j)) (N' i j)) :
    CongW (w := wc X.B.I w) p (argC X x) (tWc (D := D) ob N') := by sorry
