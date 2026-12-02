-- Prove2me | Theorems.hex_fe.hex_34.Thm_CrystallineSemistableComparison_Pb_LX_inU_map_c
-- name    : CrystallineSemistableComparison.Pb.LX.inU_map_c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:07:33.925178+00:00
-- url     : https://prove2.me/theorems/fe3454c5-679a-52e8-bf2e-f8406540367d
-- title:
--   LX: in U map c
-- statement:
--   The LX construction uses the in U map c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/LocExactC.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/LocExactC.lean#L21-L27

import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_46.hex_c6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocExactA
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_00.hex_c7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocExactC
import Theorems.hex_34.hex_49.Thm_GlobalTheory_CompanionTheory_ConeZcls_exists_unit_lift
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_CompanionTheory_ConeZcls_pt_map
import Theorems.hex_4a.hex_ab.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_isUnit
import Theorems.hex_46.hex_63.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_mul
import Theorems.hex_7b.hex_42.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.ConeZcls (ub ub_mul ub_nat ub_isUnit exists_unit_lift pt_map)
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LX
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}

theorem CrystallineSemistableComparison.Pb.LX.inU_map_c {V : X.Opens} {T T' : Thick (smFun X q)} (f : T ⟶ T') (h : InU V T) : InU V T' := by sorry
