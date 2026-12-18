-- Prove2me | Theorems.hex_fc.hex_a8.Thm_GlobalTheory_GroupBplus_Aff_Divis_nonempty_section
-- name    : GlobalTheory.GroupBplus.Aff.Divis.nonempty_section
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:45:57.261479+00:00
-- url     : https://prove2.me/theorems/fca88c81-ddcb-5bf0-812b-b26ca84bfaaa
-- title:
--   Divis: nonempty section
-- statement:
--   The Divis construction uses the nonempty section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianLocalPointDivisible.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianLocalPointDivisible.lean#L20-L29

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_26.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselianLocalRingOfIsAlgClosed
import Definitions.hex_c9.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowFlatLocallyQuasiFinite
import Definitions.hex_4b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionUniqueness
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianMulNatSurjectiveStatement
import Definitions.hex_29.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFlatQuasiSectionStatement
import Definitions.hex_18.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianLocalPointDivisible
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

theorem GlobalTheory.GroupBplus.Aff.Divis.nonempty_section : ∀ (S K A : Type) [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Field K] [IsAlgClosed K]
    [Algebra S K] [IsFractionRing S K] [CommRing A] [Algebra S A], Module.Finite S A → Module.Flat S A → Nontrivial A →
    Nonempty (A →ₐ[S] S) := by sorry
