-- Prove2me | Theorems.hex_df.hex_01.Thm_GlobalTheory_FinitePartTower_nonempty_finTower
-- name    : GlobalTheory.FinitePartTower.nonempty_finTower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:54:26.485496+00:00
-- url     : https://prove2.me/theorems/df01e21d-85f5-5687-93f9-34fc3d936658
-- title:
--   Finite Part Tower: nonempty fin Tower
-- statement:
--   The Finite Part Tower construction uses the nonempty fin Tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianExtensionAbelianGenericHenselian.lean#L154-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianExtensionAbelianGenericHenselian.lean#L154-L183

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_8e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapDegEqPowMulCard
import Definitions.hex_91.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueOfIsAdicColimit
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_74.hex_56.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFiniteFlatTorsionOfIsGt
import Definitions.hex_1b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfBijectiveAffinePts
import Definitions.hex_27.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianExtensionAbelianGenericHenselian
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_9a.hex_c3.Thm_GlobalTheory_Mean4O_TieArOn_thick

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt GlobalTheory.AdicColimit IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out (thick thickObj thickMap jK)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FinitePartTower

theorem GlobalTheory.FinitePartTower.nonempty_finTower {p : ℕ} {R : Type} [CommRing R] {Γ : PDivGroup p R} {G Gt : Over (Sp R)} [GrpObj G]
    [GrpObj Gt] [IsSeparated G.hom] (u : Γ.TorsionTower Gt)
    (J : ∀ (T : Over (Sp R)), IsFinite T.hom → ((T ⟶ Gt) →* (T ⟶ G))) (hJ : ∀ T hT, Function.Bijective (J T hT))
    (hn : ∀ T hT T' hT' (r : T' ⟶ T) (y : T ⟶ Gt), J T' hT' (r ≫ y) = r ≫ J T hT y) : Nonempty (FinTower Γ G) := by sorry
