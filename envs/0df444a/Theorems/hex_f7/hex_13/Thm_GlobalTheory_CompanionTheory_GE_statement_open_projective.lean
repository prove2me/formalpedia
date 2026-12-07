-- Prove2me | Theorems.hex_f7.hex_13.Thm_GlobalTheory_CompanionTheory_GE_statement_open_projective
-- name    : GlobalTheory.CompanionTheory.GE.statement_open_projective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:24:47.685602+00:00
-- url     : https://prove2.me/theorems/f713e408-d55b-52a2-817a-f38199cd42b7
-- title:
--   GE: statement open projective
-- statement:
--   The GE construction uses the statement open projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalExistenceProjectiveOpen.lean#L39-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalExistenceProjectiveOpen.lean#L39-L56

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_95.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedNoetherianStatement
import Definitions.hex_42.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishingOfGradedNoetherianStatement
import Definitions.hex_68.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformGenerationOfVanishingStatement
import Definitions.hex_3e.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AmpleTwistedSectionsApproximationStatement
import Definitions.hex_50.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedSectionsFiniteGeneratorsStatement
import Definitions.hex_0f.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedSectionsUniformGeneratorsStatement
import Definitions.hex_de.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoherentExtensionSurjectionOpenStatement
import Definitions.hex_92.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionOpenStatement
import Definitions.hex_d3.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionSubobjectStatement
import Definitions.hex_27.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemOpenIdealContainmentStatement
import Definitions.hex_26.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalExistenceProjectiveOpen
import Theorems.hex_6e.hex_34.Thm_P2M_UpperTheory_Reformulated_B_LimitOfFinite_exists_limit_of_finite__77fbe7ded2da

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE

theorem GlobalTheory.CompanionTheory.GE.statement_open_projective : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A), IsAdicComplete I A → ∀ {N : ℕ} {Y : Scheme.{0}} (i : Y ⟶ projectiveSpace A N), IsClosedImmersion i → ∀ (O : Y.Opens), letI : (O : Scheme.{0}).Over (Spec (.of A)) := ⟨O.ι ≫ i ≫ ProjSpace.toSpecBase A N⟩; Statement I (⊥ : (O : Scheme.{0}).IdealSheafData) := by sorry
