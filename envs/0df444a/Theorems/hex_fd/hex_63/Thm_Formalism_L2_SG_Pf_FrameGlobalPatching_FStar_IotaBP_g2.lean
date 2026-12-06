-- Prove2me | Theorems.hex_fd.hex_63.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_IotaBP_g2
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP.g2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:32:57.610378+00:00
-- url     : https://prove2.me/theorems/fd63e9c0-7efc-5748-ab81-ec47c73d69a4
-- title:
--   Iota BP: g2
-- statement:
--   The Iota BP construction uses the g2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIIotaB.lean#L41-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIIotaB.lean#L41-L71

import Mathlib
import Definitions.hex_44.hex_d6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIIotaA
import Definitions.hex_19.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIIotaB
import Theorems.hex_77.hex_ca.Thm_PI_TCS_TrE_perp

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP.g2 {Λ : Submodule (𝓞 D.host.E) (VS D).V} {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T)
    (F' : LFlag (VS D) D.R.rS T') (t : Loc.Term (Vp D p) (Zd.M p) D.R.rS) (hLam : t.abelian₂ = lattice₂ D Zd.M p Λ)
    (g : Loc.SplitG (Zd.M p).L) (hs : (Zd.M p).split = some g) {y y' : (VS D).V} (hy : y ∈ Λ) (hy' : y' ∈ Λ)
    (hp1 : baseChange₂ D p y ∈ (locH Zd p).perp ((locH Zd p).X t.f))
    (hp2 : baseChange₂ D p y' ∈ (locH Zd p).perp ((locH Zd p).X t.f'))
    (hmem : ((locH Zd p).mkW t.f' ⟨baseChange₂ D p y', hp2⟩, (locH Zd p).mkW t.f ⟨baseChange₂ D p y, hp1⟩) ∈
      (locH Zd p).iotaGraph g t)
    (hA : ∀ v ∈ lattice₂ D Zd.M p Λ, v ∈ (locH Zd p).X t.f → v ∈ lattice₂ D Zd.M p (XLam Λ F))
    (hB : ∀ v ∈ lattice₂ D Zd.M p Λ, v ∈ (locH Zd p).X t.f' → v ∈ lattice₂ D Zd.M p (XLam Λ F')) :
    baseChange₂ D p (y - y') ∈ lattice₂ D Zd.M p (NgX Λ (gS D) F F') := by sorry
