-- Prove2me | Theorems.hex_fd.hex_a4.Thm_GlobalTheory_LabTrans_qkExt_inj
-- name    : GlobalTheory.LabTrans.qkExt_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:00:11.47677+00:00
-- url     : https://prove2.me/theorems/fda40446-246d-558a-aa9a-eb5762059a78
-- title:
--   Lab Trans: qk Ext inj
-- statement:
--   The Lab Trans construction uses the qk Ext inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabelsFinExt.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabelsFinExt.lean#L33-L36

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_3d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsToricRankOne
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_fa.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullFib
import Definitions.hex_f4.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelsFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.LabTrans
open GlobalTheory.ArcPull GlobalTheory.TorusExt GlobalTheory.ArcExt ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F F' F'' : Type} [Field F] [Algebra (FractionRing R) F]
  [Field F'] [Algebra (FractionRing R) F'] [Field F''] [Algebra (FractionRing R) F''] {k : ℕ}

theorem GlobalTheory.LabTrans.qkExt_inj (hB : D.TauBimult) (f : F →ₐ[FractionRing R] F') {p q : QkPt D F k} {r : QkPt D F' k}
    (h₁ : QkExt f.toRingHom p r) (h₂ : QkExt f.toRingHom q r) : p = q := by sorry
