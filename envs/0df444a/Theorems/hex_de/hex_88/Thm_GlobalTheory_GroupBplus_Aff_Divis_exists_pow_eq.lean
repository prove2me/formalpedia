-- Prove2me | Theorems.hex_de.hex_88.Thm_GlobalTheory_GroupBplus_Aff_Divis_exists_pow_eq
-- name    : GlobalTheory.GroupBplus.Aff.Divis.exists_pow_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:27:28.799533+00:00
-- url     : https://prove2.me/theorems/de885387-4ba8-50b0-bf65-7e032154ce9e
-- title:
--   Divis: exists pow eq
-- statement:
--   The Divis construction uses the exists pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianLocalPointDivisible.lean#L31-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianLocalPointDivisible.lean#L31-L82

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_26.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianLocalRingOfIsAlgClosed
import Definitions.hex_c9.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowFlatLocallyQuasiFinite
import Definitions.hex_4b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionUniqueness
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianMulNatSurjectiveStatement
import Definitions.hex_29.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFlatQuasiSectionStatement
import Definitions.hex_18.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianLocalPointDivisible
import Theorems.hex_7e.hex_c9.Thm_GlobalTheory_EmbSpan_exists_pow_eq
import Theorems.hex_e5.hex_9f.Thm_GlobalTheory_GoodPoint_exists_pow_eq
import Theorems.hex_2d.hex_7d.Thm_GlobalTheory_PerfdCompletion_exists_pow_eq
import Theorems.hex_62.hex_77.Thm_GlobalTheory_SecPow_exists_pow_eq
import Theorems.hex_38.hex_5d.Thm_GlobalTheory_SerreLemma_exists_pow_eq
import Theorems.hex_7c.hex_93.Thm_GlobalTheory_TorusExt_exists_pow_eq
import Theorems.hex_26.hex_3e.Thm_GlobalTheory_ValuesTorsion_exists_pow_eq
import Theorems.hex_da.hex_ad.Thm_Reformulated_AutPerF_IsUnitBall_exists_pow_eq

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff GlobalTheory.GroupBplus.Aff.Divis

theorem GlobalTheory.GroupBplus.Aff.Divis.exists_pow_eq : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (q : PrimeSpectrum R) (x : SpAlg R (Localization.AtPrime q.asIdeal) ⟶ G) (m : ℕ), m ≠ 0 → ∃ y, y ^ m = x := by sorry
