-- Prove2me | Definitions.hex_e6.hex_fd.Def_BruhatTits
-- name    : BruhatTits
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-21T11:28:07.233007+00:00
-- url     : https://prove2.me/theorems/e6fd3044-f8e5-4e0c-b098-029ac45ef1eb
-- title:
--   Bruhat Tits
-- statement:
--   Definitions and structural lemmas for Bruhat Tits, from Judith Ludwig, Christian Merten, and contributors's pinned The Bruhat–Tits tree development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/chrisflav/bruhat-tits/blob/1d61dd553feb2d1ed35c249298304b818765779c/BruhatTits.lean

import Definitions.hex_a0.hex_76.Def_BruhatTits_Cartan_Existence
import Definitions.hex_78.hex_cb.Def_BruhatTits_Cartan_Uniqueness
import Definitions.hex_47.hex_83.Def_BruhatTits_Graph_Edges
import Definitions.hex_20.hex_ab.Def_BruhatTits_Graph_Graph
import Definitions.hex_27.hex_52.Def_BruhatTits_Graph_GroupAction
import Definitions.hex_b1.hex_8f.Def_BruhatTits_Graph_Orientation
import Definitions.hex_8f.hex_81.Def_BruhatTits_Graph_Regular
import Definitions.hex_d7.hex_52.Def_BruhatTits_Graph_Tree
import Definitions.hex_77.hex_9b.Def_BruhatTits_Graph_Vertices
import Definitions.hex_46.hex_cd.Def_BruhatTits_Harmonic_Application
import Definitions.hex_59.hex_71.Def_BruhatTits_Harmonic_Basic
import Definitions.hex_07.hex_e4.Def_BruhatTits_Lattice_Basic
import Definitions.hex_7f.hex_55.Def_BruhatTits_Lattice_Construction
import Definitions.hex_b6.hex_e6.Def_BruhatTits_Lattice_Distance
import Definitions.hex_5f.hex_a7.Def_BruhatTits_Lattice_Quotient
import Definitions.hex_13.hex_d5.Def_BruhatTits_Lattice_Transvect
import Definitions.hex_41.hex_4b.Def_BruhatTits_Utils_GLSubmoduleAction
import Definitions.hex_70.hex_a2.Def_BruhatTits_Utils_GraphAction
import Definitions.hex_cf.hex_a4.Def_BruhatTits_Utils_IsBasisOn
import Definitions.hex_e8.hex_37.Def_BruhatTits_Utils_LinearAlgebra
import Definitions.hex_b4.hex_fa.Def_BruhatTits_Utils_List
import Definitions.hex_6b.hex_41.Def_BruhatTits_Utils_Matrix
import Definitions.hex_98.hex_45.Def_BruhatTits_Utils_Misc
import Definitions.hex_df.hex_d4.Def_BruhatTits_Utils_Order
import Definitions.hex_e0.hex_8c.Def_BruhatTits_Utils_RingHom
import Definitions.hex_4a.hex_c2.Def_BruhatTits_Utils_Subring
import Definitions.hex_b3.hex_f7.Def_BruhatTits_Utils_ValuationRings
set_option autoImplicit false


