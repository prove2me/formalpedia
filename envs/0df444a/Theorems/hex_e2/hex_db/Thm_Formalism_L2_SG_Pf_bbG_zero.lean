-- Prove2me | Theorems.hex_e2.hex_db.Thm_Formalism_L2_SG_Pf_bbG_zero
-- name    : Formalism.L2.SG.Pf.bbG_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:53:23.677218+00:00
-- url     : https://prove2.me/theorems/e2dbb86f-cea4-4424-9c85-dd09d51fa437
-- title:
--   Pf: bb G zero
-- statement:
--   The Pf construction uses the bb G zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportProposition.lean#L253-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportProposition.lean#L253-L260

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

theorem Formalism.L2.SG.Pf.bbG_zero {θ0 : ∀ p, Option ((M p).Cls D.R.rS)} {S : Finset (PlF D)} {w : Point D.host.E (D.R.rS + 1)}
    (hu : UnramOff M δ T T' θ0 S w) {θ : ∀ p, Option ((M p).Cls D.R.rS)} (hr : Restricted θ0 θ) {p : PlF D}
    (hp : p ∉ S) (hne : θ p ≠ θ0 p) (κ : Option D.host.E) : BBG M δ T T' w κ θ = 0 := by sorry
