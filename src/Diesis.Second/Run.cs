// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;

namespace Diesis.Second;

/// <summary>What is shared by everything in one run of the second kernel.</summary>
internal sealed class Run
{
    private readonly Action _pause;
    private int _steps;

    public Run(int rules, Action pause)
    {
        Rules = rules;
        _pause = pause;
        Terms = new Terms(new Names(), new Levels(complete: rules >= 38, Pause), Pause);
        Known = new Known(this);
    }

    /// <summary>The version of Lean whose rules apply: 36, 37 or 38 for 4.36, 4.37 and 4.38.</summary>
    public int Rules { get; }

    public Terms Terms { get; }

    public Known Known { get; }

    /// <summary>Lets the caller end the run by an exception, at the first step and then every 1024 steps.</summary>
    public void Pause()
    {
        if ((_steps++ & 1023) == 0)
        {
            _pause();
        }
    }
}
