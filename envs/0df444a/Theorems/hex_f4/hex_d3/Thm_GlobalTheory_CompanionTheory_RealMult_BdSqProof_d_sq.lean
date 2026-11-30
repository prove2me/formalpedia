-- Prove2me | Theorems.hex_f4.hex_d3.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_d_sq
-- name    : GlobalTheory.CompanionTheory.RealMult.BdSqProof.d_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:06:55.086531+00:00
-- url     : https://prove2.me/theorems/f4d3966e-ec89-5918-a23d-98a02ea40e37
-- title:
--   Bd Sq Proof: d sq
-- statement:
--   The Bd Sq Proof construction uses the d sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SgMulSelf.lean#L186-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SgMulSelf.lean#L186-L200

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_de.hex_c8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_KoszulDifferentialAnticommutator
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.BdSqProof
open GlobalTheory.CompanionTheory.RealMult
open CompanionTheory.D.LK (Pos key tc)
open Formalism.REAL (GlRel)
variable {ι R : Type} [Fintype ι] [DecidableEq ι] [Ring R] [Algebra ℂ R]
  (c : ι → ι → ι → ℂ) (L an cr : ι → R)

theorem GlobalTheory.CompanionTheory.RealMult.BdSqProof.d_sq (hL : ∀ i j, L i * L j - L j * L i = ∑ k, c i j k • L k) (h1 : ∀ i j, Commute (L i) (an j))
    (h2 : ∀ i j, Commute (L i) (cr j)) (hanti : ∀ i j k, c i j k = -c j i k)
    (hJ : ∀ p q r k, ∑ i, c p q i * c i r k + ∑ i, c q r i * c i p k + ∑ i, c r p i * c i q k = 0)
    (haa : ∀ i j, an i * an j + an j * an i = 0) (hcc : ∀ i j, cr i * cr j + cr j * cr i = 0)
    (hac : ∀ i j, an i * cr j + cr j * an i = if i = j then 1 else 0) :
    ((∑ i, L i * an i) + (1 / 2 : ℂ) • ∑ i, ∑ j, ∑ k, c i j k • (cr k * an j * an i)) *
      ((∑ i, L i * an i) + (1 / 2 : ℂ) • ∑ i, ∑ j, ∑ k, c i j k • (cr k * an j * an i)) = 0 := by sorry
