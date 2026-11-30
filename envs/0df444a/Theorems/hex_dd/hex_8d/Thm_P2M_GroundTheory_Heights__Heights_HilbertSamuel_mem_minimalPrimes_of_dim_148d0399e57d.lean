-- Prove2me | Theorems.hex_dd.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_mem_minimalPrimes_of_dim_148d0399e57d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_mem_minimalPrimes_of_dim_148d0399e57d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:28:06.530217+00:00
-- url     : https://prove2.me/theorems/dd8df513-ace3-53a6-9c06-e0390e0bcbeb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel mem minimal Primes of dim 148d0399e57d: P2 M Ground Theory Heights  Heights Hilbert Samuel mem minimal Primes of dim 148d0399e57d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel mem minimal Primes of dim 148d0399e57d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel mem minimal Primes of dim 148d0399e57d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbert.lean#L94-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbert.lean#L94-L116

import Mathlib
import Definitions.hex_a4.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsModulePieceHilbert
import Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_a6.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_mem_minimalPrimes_of_dim_148d0399e57d {J₂ q : Ideal (MRing ι)} {d : ℕ} (hq : q.IsPrime) (hrel : IsRelevant q)
    (hJq : J₂ ≤ q)
    (hdim : ∀ W : Ideal (MRing ι), W.IsPrime → J₂ ≤ W → IsRelevant W →
      ringKrullDim (MRing ι ⧸ W) ≤ ((d + Fintype.card K : ℕ) : WithBot ℕ∞))
    (hqd : ringKrullDim (MRing ι ⧸ q) = ((d + Fintype.card K : ℕ) : WithBot ℕ∞)) :
    q ∈ J₂.minimalPrimes := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«mem_minimalPrimes_of_dim» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_mem_minimalPrimes_of_dim_148d0399e57d
