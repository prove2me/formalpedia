-- Prove2me | Theorems.hex_fc.hex_06.Thm_GlobalTheory_CompanionTheory_FormalAlg_quadric_app_iff
-- name    : GlobalTheory.CompanionTheory.FormalAlg.quadric_app_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:05:16.234207+00:00
-- url     : https://prove2.me/theorems/fc062500-a6ea-5557-b2c6-33bc4abfa26d
-- title:
--   Formal Alg: quadric app iff
-- statement:
--   The Formal Alg construction uses the quadric app iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalSectionsCompatibleSystem.lean#L160-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalSectionsCompatibleSystem.lean#L160-L180

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_2c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystem
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg

theorem GlobalTheory.CompanionTheory.FormalAlg.quadric_app_iff {R : Type} [CommRing R] {M : ℕ} {T : Scheme.{0}} (φ : T ⟶ PSpace R M)
    (a b c d : Fin (M + 1)) :
    (∀ k : PUnit → Fin (M + 1), (Cartier.secPull (coord R M a) φ).f k * (Cartier.secPull (coord R M b) φ).f k =
        (Cartier.secPull (coord R M c) φ).f k * (Cartier.secPull (coord R M d) φ).f k) ↔
      ∀ i, (φ.app (chart R M i)).hom (MvPolynomial.aeval (ratio R M i)
        (MvPolynomial.X a * MvPolynomial.X b - MvPolynomial.X c * MvPolynomial.X d :
          MvPolynomial (Fin (M + 1)) R)) = 0 := by sorry
