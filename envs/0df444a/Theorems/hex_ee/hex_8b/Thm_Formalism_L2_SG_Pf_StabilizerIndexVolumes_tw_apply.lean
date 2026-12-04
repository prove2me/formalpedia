-- Prove2me | Theorems.hex_ee.hex_8b.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tw_apply
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.tw_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:25:44.3981+00:00
-- url     : https://prove2.me/theorems/ee8ba41f-3a5d-5629-a785-329a42241e77
-- title:
--   Stabilizer Index Volumes: tw apply
-- statement:
--   The Stabilizer Index Volumes construction uses the tw apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SpanPerpZero.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SpanPerpZero.lean#L58-L60

import Mathlib
import Definitions.hex_f5.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBCongruence
import Definitions.hex_c4.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SpanPerpZero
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
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T T' : E}
  (F : Formalism.MainNotions.S.FlagG S r T) (F' : Formalism.MainNotions.S.FlagG S r T') (L : Matrix (Fin (r + 1)) (Fin (r + 1)) E)
variable {F F' L}
variable (F F' L)
variable {F F' L}

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.tw_apply (hL : IsUnit L.det) (hZ : IsUnit (Formalism.MainNotions.S.Zhat F F').det) (hG : IsUnit (gramOf (gg F F')).det)
    (β : Matrix.GeneralLinearGroup (Fin (r + 1)) E) (v : S.V) :
    tw F F' L hL hZ hG β v = sL (gg F F') (UU (Pm L (β : Matrix _ _ E)) (P'm F F' L (β : Matrix _ _ E))) v := by sorry
