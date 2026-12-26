// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Second;

/// <summary>Lean refuses the file: the message says which rule was broken.</summary>
internal sealed class RefusedException(string message) : Exception(message);

/// <summary>This kernel gives no answer: the message says what it could not do.</summary>
internal sealed class CannotFinishException(string message) : Exception(message);
