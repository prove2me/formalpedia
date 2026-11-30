-- Prove2me | Theorems.hex_de.hex_17.Thm_Formalism_L2_SG_Pf_ktopG_hasSum
-- name    : Formalism.L2.SG.Pf.ktopG_hasSum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:50:39.096833+00:00
-- url     : https://prove2.me/theorems/de1716a6-739b-4781-aab5-5f63befb6ae8
-- title:
--   Pf: ktop G has Sum
-- statement:
--   The Pf construction uses the ktop G has Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportProposition.lean#L262-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportProposition.lean#L262-L303

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.SupportG
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
variable {M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep} {δ : ∀ p, (D.s.atP p).Fp} {T T' : ℕ}

theorem Formalism.L2.SG.Pf.ktopG_hasSum {θ0 : ∀ p, Option ((M p).Cls D.R.rS)} {S : Finset (PlF D)} {w w' : Point D.host.E (D.R.rS + 1)}
    (hk : kind w = kind w') (hu : UnramOff M δ T T' θ0 S w) (hu' : UnramOff M δ T T' θ0 S w')
    (hs : ∀ p ∈ S, BBsq M δ T T' p w) (hs' : ∀ p ∈ S, BBsq M δ T T' p w') :
    HasSum (fun θ : {θ : ∀ p, Option ((M p).Cls D.R.rS) // Restricted θ0 θ} =>
      BBG M δ T T' w (kind w) θ.1 * starRingEnd ℂ (BBG M δ T T' w' (kind w) θ.1) / autG M θ.1)
      (KtopG M δ T T' w w') := by sorry
