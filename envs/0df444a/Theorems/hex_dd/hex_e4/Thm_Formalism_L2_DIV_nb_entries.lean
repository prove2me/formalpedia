-- Prove2me | Theorems.hex_dd.hex_e4.Thm_Formalism_L2_DIV_nb_entries
-- name    : Formalism.L2.DIV.nb_entries
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:43:01.749977+00:00
-- url     : https://prove2.me/theorems/dde46218-4c10-51c8-955f-1721b276e6eb
-- title:
--   DIV: nb entries
-- statement:
--   The DIV construction uses the nb entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean#L421-L435
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/NablaIndependenceHolds.lean#L421-L435

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow

theorem Formalism.L2.DIV.nb_entries (w : HeightOneSpectrum (𝓞 K)) (M : Submodule (𝓞 K) (Fin n → K)) (B : GL (Fin n) K)
    (hB : IsBasisAt w M B) (d : 𝓞 K) (h1 : ∀ x ∈ M, d • x ∈ colLat (1 : GL (Fin n) K))
    (h2 : ∀ x ∈ colLat (1 : GL (Fin n) K), d • x ∈ M) :
    (∀ a b, algebraMap (𝓞 K) K d * (B : Matrix (Fin n) (Fin n) K) a b ∈
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (1 : Submodule (𝓞 K) K)) ∧
    (∀ a b, algebraMap (𝓞 K) K d * ((B⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b ∈
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (1 : Submodule (𝓞 K) K)) := by sorry
