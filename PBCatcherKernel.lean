/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
-- Kernel (PB proof checking infrastructure)
import PBCatcher.PseudoBoolean
import PBCatcher.FromVeriPB
import PBCatcher.ReflectCheck
import PBCatcher.ReflectFast
import PBCatcher.Reflect
import PBCatcher.Dominance
import PBCatcher.ReflectFastRefine
import PBCatcher.NormalizeRefine
import PBCatcher.NormalizeFRefine
import PBCatcher.FConstrRefine
import PBCatcher.IndexRefine
import PBCatcher.StepRefine
import PBCatcher.ReflectCmd
import PBCatcher.OPBSpecCore
import PBCatcher.OPBSpec
import PBCatcher.OPBSemantics
import PBCatcher.OPBRefine

-- Tests (kernel rules + reflection checker)
import PBCatcher.Tests.Basic
import PBCatcher.Tests.Diverse
import PBCatcher.Tests.Reflect
import PBCatcher.Tests.Normalize
import PBCatcher.Tests.Differential
import PBCatcher.Tests.FastConstr
import PBCatcher.Tests.ParseV3
import PBCatcher.Tests.OPBParse
import PBCatcher.Tests.OPBSpec
