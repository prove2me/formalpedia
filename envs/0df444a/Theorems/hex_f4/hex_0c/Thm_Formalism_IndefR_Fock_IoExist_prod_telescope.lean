-- Prove2me | Theorems.hex_f4.hex_0c.Thm_Formalism_IndefR_Fock_IoExist_prod_telescope
-- name    : Formalism.IndefR.Fock.IoExist.prod_telescope
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:56:32.780713+00:00
-- url     : https://prove2.me/theorems/f40c622a-ee0c-5c0f-a575-bef915276be1
-- title:
--   Io Exist: prod telescope
-- statement:
--   The Io Exist construction uses the prod telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L568-L575
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L568-L575

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}

theorem Formalism.IndefR.Fock.IoExist.prod_telescope {M : Type*} [CommMonoid M] (g : ℕ → M) (f : ℕ → ℕ) (hf : Antitone f) (P : ℕ) :
    (∏ i ∈ Finset.range P, (∏ α ∈ Finset.range (i + 1), g α) ^ (f i - f (i + 1))) *
        (∏ α ∈ Finset.range P, g α) ^ f P = ∏ α ∈ Finset.range P, g α ^ f α := by sorry
