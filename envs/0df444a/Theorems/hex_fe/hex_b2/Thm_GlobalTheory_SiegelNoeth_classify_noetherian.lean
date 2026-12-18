-- Prove2me | Theorems.hex_fe.hex_b2.Thm_GlobalTheory_SiegelNoeth_classify_noetherian
-- name    : GlobalTheory.SiegelNoeth.classify_noetherian
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T04:51:56.111172+00:00
-- url     : https://prove2.me/theorems/feb29f12-3ea4-54e8-bee9-f49229d7bf72
-- title:
--   Siegel Noeth: classify noetherian
-- statement:
--   The Siegel Noeth construction uses the classify noetherian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelFamilyClassifiesNoetherian.lean#L24-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelFamilyClassifiesNoetherian.lean#L24-L52

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChange
import Definitions.hex_d1.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyClassifiesNoetherianLocalStatement
import Definitions.hex_36.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelClassifiedAtPrimeSpreadsBasicOpenStatement
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyClassifiedOfLocalStatement
import Definitions.hex_40.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelFamilyClassifiesNoetherian
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegelNoeth

theorem GlobalTheory.SiegelNoeth.classify_noetherian : ∀ (g n : ℕ), 1 ≤ g → 3 ≤ n → Odd n → ∀ F : SFam g n (zetaAway n), ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (β : cycAway n →+* R) (c : SiegPre g n (zetaAway n) (spMap β)), c.Principal → ∃ f : Sp R ⟶ F.X, f ≫ F.s = spMap β ∧ SiegPB c F.univ f := by sorry
