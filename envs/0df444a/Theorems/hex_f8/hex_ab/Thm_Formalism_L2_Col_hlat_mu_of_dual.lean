-- Prove2me | Theorems.hex_f8.hex_ab.Thm_Formalism_L2_Col_hlat_mu_of_dual
-- name    : Formalism.L2.Col.hlat_mu_of_dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:54:16.05356+00:00
-- url     : https://prove2.me/theorems/f8ab97d5-770f-51b0-bcdd-761e8f07fe71
-- title:
--   Col: hlat mu of dual
-- statement:
--   The Col construction uses the hlat mu of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BzdConjTTranspose.lean#L42-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BzdConjTTranspose.lean#L42-L58

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Definitions.hex_81.hex_52.Def_Formalism_LocalToGlobal_Columns_BzdConjTTranspose
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality Formalism.HermitianLatticesTheory

theorem Formalism.L2.Col.hlat_mu_of_dual {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] (A : HLat K) (hG : A.Good)
    (hr : 0 < A.rank) (L' : Submodule (𝓞 K) A.V) (hL' : L'.FG) (ψ : A.V →ₗ[K] Module.Dual K A.V) (hψ : Function.Injective ψ)
    (hmap : L'.map (ψ.restrictScalars (𝓞 K)) = A.dualL)
    (hnorm : ∀ v x, Formalism.HermitianLatticesTheory.normAt A.dualB A.dualX v (ψ x) = Formalism.HermitianLatticesTheory.normAt A.b A.X v x) :
    (withL A L').mu = -A.mu := by sorry
