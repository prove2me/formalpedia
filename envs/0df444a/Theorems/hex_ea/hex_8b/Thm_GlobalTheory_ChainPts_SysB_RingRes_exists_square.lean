-- Prove2me | Theorems.hex_ea.hex_8b.Thm_GlobalTheory_ChainPts_SysB_RingRes_exists_square
-- name    : GlobalTheory.ChainPts.SysB.RingRes.exists_square
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:42:08.44784+00:00
-- url     : https://prove2.me/theorems/ea8b85a6-63dc-5f4a-8117-ca9d38faabcc
-- title:
--   Ring Res: exists square
-- statement:
--   The Ring Res construction uses the exists square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaMapPolBCBijective.lean#L142-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaMapPolBCBijective.lean#L142-L181

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_5a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageFiniteProjective
import Definitions.hex_79.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapPolBCBijective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_df.hex_3f.Thm_GlobalTheory_GenericIso_exists_square
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_HilbertSamuel_Data_IntegralBound_baseChange
import Theorems.hex_7f.hex_bd.Thm_GlobalTheory_HilbertSamuel_Geo_Positivity_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_ff.hex_5c.Thm_GlobalTheory_SiegelComparison_exists_square
import Theorems.hex_a0.hex_f8.Thm_GlobalTheory_SquarePol_exists_square
import Theorems.hex_48.hex_4f.Thm_GlobalTheory_TorsionTranslate_exists_square
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory NumberField WithConv
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.RingChain
open GlobalTheory.GroupBplus (IsPropG TorsionMap dualVec)
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB GlobalTheory.ChainPts.SysB.RingRes
variable {p : ℕ} [Fact p.Prime] {A A' : Type} [CommRing A] [CommRing A'] {GG : PDivGroup p A} {GG' : PDivGroup p A'}
variable [Algebra A A'] (f : GG' ≅ GG.baseChange A')
omit [Fact p.Prime]

theorem GlobalTheory.ChainPts.SysB.RingRes.exists_square (R R' : Type) [CommRing R] [CommRing R'] [Algebra A R] [Algebra A' R'] [Algebra R R']
    (hσ : ∀ a, algebraMap R R' (algebraMap A R a) = algebraMap A' R' (algebraMap A A' a)) :
    ∃ (s : SemiHom (algebraMap R R') (GG'.baseChange R') (GG.baseChange R))
      (F : (GG.baseChange R).baseChange R' ⟶ GG'.baseChange R'), IsIso F ∧
      (∀ n a, s.app n (1 ⊗ₜ a) = 1 ⊗ₜ f.hom.app n (1 ⊗ₜ a)) ∧
      ∀ n a, F.app n (1 ⊗ₜ f.hom.app n (1 ⊗ₜ a)) = 1 ⊗ₜ (1 ⊗ₜ a) := by sorry
