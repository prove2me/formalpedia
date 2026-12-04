-- Prove2me | Theorems.hex_ee.hex_cf.Thm_Formalism_L2_Col_blockTriangular_maps_flag
-- name    : Formalism.L2.Col.blockTriangular_maps_flag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:29:51.506971+00:00
-- url     : https://prove2.me/theorems/eecf2220-391b-5852-9f38-32c3a30fb3cc
-- title:
--   Col: block Triangular maps flag
-- statement:
--   The Col construction uses the block Triangular maps flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L221-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdBasisFlagSubmoduleOfBlockTriangular.lean#L221-L249

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.blockTriangular_maps_flag (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {k₀ rS r t n c s : ℕ}
    (hr : k₀ + rS < r) (hs : s < r ∨ ∃ i, s = r + i * t) {κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hκ : κ ∈ stabL E (n + c) (LocE.lamY P q n c fun i => i + 1))
    (hB : (ob2M P q κ).BlockTriangular fun l => betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n l.1))
    {x : Sp E (n + c)} (hx : x ∈ LocE.flagS P q k₀ rS n c s) : κ x ∈ LocE.flagS P q k₀ rS n c s := by sorry
