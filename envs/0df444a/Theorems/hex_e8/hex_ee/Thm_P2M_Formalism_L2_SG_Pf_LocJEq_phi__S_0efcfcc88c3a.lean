-- Prove2me | Theorems.hex_e8.hex_ee.Thm_P2M_Formalism_L2_SG_Pf_LocJEq_phi__S_0efcfcc88c3a
-- name    : P2M_Formalism_L2_SG_Pf_LocJEq_phi__S_0efcfcc88c3a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:18:42.652425+00:00
-- url     : https://prove2.me/theorems/e8ee50ff-0be6-5d46-b43f-88479d111630
-- title:
--   P2 M Formalism L2 SG Pf Loc JEq phi  S 0efcfcc88c3a: P2 M Formalism L2 SG Pf Loc JEq phi  S 0efcfcc88c3a
-- statement:
--   The P2 M Formalism L2 SG Pf Loc JEq phi  S 0efcfcc88c3a construction uses the P2 M Formalism L2 SG Pf Loc JEq phi  S 0efcfcc88c3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocJEq.lean#L129-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LocJEq.lean#L129-L140

import Mathlib
import Definitions.hex_f8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopTermLem
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_69.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.RealObj
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocJEq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ)
variable (hB : WuBessel C)

theorem P2M_Formalism_L2_SG_Pf_LocJEq_phi__S_0efcfcc88c3a (u u' : D.what₂.Word) (τ : D.what₂.Tau) (γ z : Formalism.REAL.UJ (X.B.I.ε (vOf X τ))) :
    (locS hB u u' τ).Φ' (Matrix.of (Smap C τ γ z)) = sclOf hB u u' τ • X.Wloc u' (vOf X τ) (γ⁻¹ * z) := by sorry

alias «Formalism».«L2».«SG».«Pf».«LocJEq».«phi'_S» := P2M_Formalism_L2_SG_Pf_LocJEq_phi__S_0efcfcc88c3a
