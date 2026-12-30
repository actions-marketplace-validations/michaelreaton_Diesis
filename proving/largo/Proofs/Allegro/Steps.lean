-- Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
-- SPDX-License-Identifier: Apache-2.0

import Allegro.Laws
import ConLeche.Model.IndTier
import CheckedFunctions

/-!
A run in which each declaration is checked in one of two ways: by con-leche's own check, or, if it is a theorem, a definition or an opaque constant, by the same check with answers about types that are derived in another way.
-/

transport ConLeche.Model.thmStep ConLeche.Model.defnStep ConLeche.Model.opaqueStep ConLeche.Semantics.declRun_envWF ConLeche.Semantics.checkDeclRun_of
  ConLeche.Cached.checkDecl_pushes ConLeche.Cached.checkDecl_fresh ConLeche.Model.checkDecl_new ConLeche.Model.strLawS_step
