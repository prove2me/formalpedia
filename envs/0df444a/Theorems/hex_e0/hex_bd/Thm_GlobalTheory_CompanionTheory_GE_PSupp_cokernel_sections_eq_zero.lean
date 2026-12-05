-- Prove2me | Theorems.hex_e0.hex_bd.Thm_GlobalTheory_CompanionTheory_GE_PSupp_cokernel_sections_eq_zero
-- name    : GlobalTheory.CompanionTheory.GE.PSupp.cokernel_sections_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:46:33.766889+00:00
-- url     : https://prove2.me/theorems/e0bd88ed-4b27-5b31-bcc5-5ce8dfc317ce
-- title:
--   PSupp: cokernel sections eq zero
-- statement:
--   The PSupp construction uses the cokernel sections eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionsEqUnivOffBadSupport.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SectionsEqUnivOffBadSupport.lean#L36-L41

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_61.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsetOfClosedFibre
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Definitions.hex_c5.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionsEqUnivOffBadSupport
import Theorems.hex_33.hex_98.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_univ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.PSupp
noncomputable section
variable {X : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.GE.PSupp.cokernel_sections_eq_zero {P : X.Modules} [P.IsQuasicoherent] (S : Subobject P)
    [(S : X.Modules).IsQuasicoherent] {V : X.Opens} (hV : IsAffineOpen V)
    (hS : secs S V = Set.univ) (s : Γ(cokernel S.arrow, V)) : s = 0 := by sorry
