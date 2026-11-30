-- Prove2me | Theorems.hex_e4.hex_0b.Thm_Formalism_L2_DIV_dualFr_tauLat_isLattice
-- name    : Formalism.L2.DIV.dualFr_tauLat_isLattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:22:09.220899+00:00
-- url     : https://prove2.me/theorems/e40be5ae-c141-43e0-a26f-cd876288d616
-- title:
--   DIV: dual Fr tau Lat is Lattice
-- statement:
--   The DIV construction uses the dual Fr tau Lat is Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModAt.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModAt.lean#L25-L27

import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K) (lam : ι → DomWeight n)

theorem Formalism.L2.DIV.dualFr_tauLat_isLattice (τ : ι) (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.IsLattice E L) :
    Submodule.IsLattice K (dualFr (tauLat emb τ L)) := by sorry
