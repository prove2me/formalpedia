-- Prove2me | Theorems.hex_dc.hex_9e.Thm_GlobalTheory_CompanionTheory_HLCMul_char_mul
-- name    : GlobalTheory.CompanionTheory.HLCMul.char_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:57:35.526208+00:00
-- url     : https://prove2.me/theorems/dc9e99c1-0531-5752-a087-d4955d9be472
-- title:
--   HLCMul: char mul
-- statement:
--   The HLCMul construction uses the char mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalCharacterInducedTied.lean#L17-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalCharacterInducedTied.lean#L17-L50

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_9b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LineOfSingleJump
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentsCrystallineLettersFinrank
import Definitions.hex_4f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankDdRFinsum
import Definitions.hex_c7.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharacterInducedTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HLCMul
open Formalism.MainNotions.N Module

theorem GlobalTheory.CompanionTheory.HLCMul.char_mul {l : ℕ} [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (K LL : FinExt l) (hcard : Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥K.1)
    (ν₁ ν₂ ν₃ : Representation ↥LL.1 ↥(GK K) (Fin 1 → ↥LL.1)) (χ₁ χ₂ : ↥(GK K) → ↥LL.1)
    (h₂ : ∀ g x, ν₂ g x = χ₂ g • x) (h₁ : ∀ g x, ν₁ g x = χ₁ g • x)
    (h₃ : ∀ g x, ν₃ g x = (χ₁ g * χ₂ g) • x)
    (J₁ J₂ : (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) → ℤ)
    (d₂ : IsDR (P.PD K) ν₂)
    (m₁ : ∀ τ a, multV (P.PD K) ν₁ τ a = if a = J₁ τ then 1 else 0)
    (m₂ : ∀ τ a, multV (P.PD K) ν₂ τ a = if a = J₂ τ then 1 else 0) :
    IsDR (P.PD K) ν₃ ∧ ∀ τ a, multV (P.PD K) ν₃ τ a = if a = J₁ τ + J₂ τ then 1 else 0 := by sorry
