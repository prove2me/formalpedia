-- Prove2me | Theorems.hex_fd.hex_10.Thm_UpperTheory_Gal_KunnethLefschetz_lowTL_holds
-- name    : UpperTheory.Gal.KunnethLefschetz.lowTL_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:15:24.650312+00:00
-- url     : https://prove2.me/theorems/fd109154-3d25-5030-890f-471c2a2566dd
-- title:
--   Kunneth Lefschetz: low TL holds
-- statement:
--   The Kunneth Lefschetz construction uses the low TL holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/PLowTL.lean#L135-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/PLowTL.lean#L135-L150

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_c7.hex_51.Def_Development_EtaleCohomology_EtaleTrace_TorsionH0PointOfTwistCoverCocycle
import Definitions.hex_73.hex_f5.Def_Development_EtaleCohomology_EtaleTrace_PtCoverPf
import Definitions.hex_20.hex_00.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPfSplit
import Definitions.hex_d6.hex_18.Def_Development_EtaleCohomology_EtaleTrace_PrimSplitPf
import Definitions.hex_03.hex_40.Def_Development_EtaleCohomology_EtaleTrace_CocEqPf
import Definitions.hex_40.hex_56.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionConstantOnPointsOfConnected
import Definitions.hex_21.hex_ac.Def_Development_EtaleCohomology_EtaleTrace_PtCovPf
import Definitions.hex_7f.hex_0f.Def_Development_EtaleCohomology_EtaleTrace_TateTwistSectionConstantOnPointsOfTwLocPtCov
import Definitions.hex_a4.hex_cc.Def_Development_EtaleCohomology_TateTwists_TwLocPfR
import Definitions.hex_7d.hex_30.Def_Development_EtaleCohomology_TateTwists_TwSecLocPfZarR
import Definitions.hex_b3.hex_c0.Def_Development_EtaleCohomology_TateTwists_AlgPowPfR
import Definitions.hex_c2.hex_0c.Def_Development_EtaleCohomology_TateTwists_TwTorsPfR
import Definitions.hex_37.hex_50.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_PLowTL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace CochainComplex.HomComplex
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz

theorem UpperTheory.Gal.KunnethLefschetz.lowTL_holds : LowTL := by sorry
