-- Prove2me | Theorems.hex_f9.hex_72.Thm_GlobalTheory_T_siegel_stabilizer_arch
-- name    : GlobalTheory.T.siegel_stabilizer_arch
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:39:08.187738+00:00
-- url     : https://prove2.me/theorems/f97207ee-bbef-5ad1-b2c6-a196e1f9797a
-- title:
--   T: siegel stabilizer arch
-- statement:
--   The T construction uses the siegel stabilizer arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelStabilizerArchStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelStabilizerArchStatement.lean#L10-L11

import Mathlib
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelStabilizerArch
import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
import Definitions.hex_93.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingHeightAtRealPlaceLeOne
import Definitions.hex_7c.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelStabilizerArchStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegel_stabilizer_arch : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), J.det ≠ 0 → ∀ (Q : Matrix (Fin (n + n)) (Fin (n + n)) E) (h : Q = dblGram finSumFinEquiv J) (w : InfinitePlace F) (τ : EmbOver E w) (b : GL (Fin n) (w.Completion ⊗[F] E)) (g : GArch σ J w) (p : siegelH w.Completion σ Q) (k : GArch σ Q w), k ∈ KArch σ Q w b → ioH w.Completion σ h (g, 1) = p * k → ‖infEmb τ (aH w.Completion σ Q p).1‖ ^ 2 * ‖((2 : ℂ)⁻¹ • (1 + inFrame σ J τ b g * (inFrame σ J τ b g)ᴴ)).det‖ = 1 := by sorry
