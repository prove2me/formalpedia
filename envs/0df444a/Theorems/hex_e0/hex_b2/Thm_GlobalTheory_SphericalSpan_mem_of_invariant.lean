-- Prove2me | Theorems.hex_e0.hex_b2.Thm_GlobalTheory_SphericalSpan_mem_of_invariant
-- name    : GlobalTheory.SphericalSpan.mem_of_invariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:29:00.187937+00:00
-- url     : https://prove2.me/theorems/e0b2c758-acfc-5c72-a760-1043c804c46f
-- title:
--   Spherical Span: mem of invariant
-- statement:
--   The Spherical Span construction uses the mem of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SphericalEigenvectorGeneratesIrreducibleSubrepre.lean#L211-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SphericalEigenvectorGeneratesIrreducibleSubrepre.lean#L211-L275

import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_e8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SphericalEigenvectorGeneratesIrreducibleSubrepre
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SphericalSpan
variable {G V : Type} [Group G]
variable [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.SphericalSpan.mem_of_invariant [TopologicalSpace G] [IsTopologicalGroup G] (ρ : Representation ℂ G V)
    (K : Subgroup G) (hKo : IsOpen (K : Set G)) (hc : IsCommensurated K)
    (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hpos : ∀ v : V, v ≠ 0 → 0 < (B v v).re)
    (hB : ∀ (g : G) (v w : V), B (ρ g v) (ρ g w) = B v w) {x y : V} (hx0 : x ≠ 0)
    (hx : ∀ k ∈ K, ρ k x = x) (hE : ∀ h ∈ Hecke ℂ K, ∃ c : ℂ, heckeVec ρ K h x = c • x)
    (W : Submodule ℂ V) (hWU : W ≤ Submodule.span ℂ (Set.range fun g : G => ρ g x))
    (hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W) (hyW : y ∈ W) (hy0 : y ≠ 0) : x ∈ W := by sorry
