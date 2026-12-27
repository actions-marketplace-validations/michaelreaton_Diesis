// Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
// SPDX-License-Identifier: Apache-2.0

using System;
using System.IO;

namespace Diesis.Tests;

/// <summary>
/// A folder for the fixtures that this process prepares. A suite may run as several processes at the
/// same time, and Windows refuses to write or replace a file that another process has open. So no two
/// processes prepare their files in one place.
/// </summary>
internal static class OwnFolder
{
    private static readonly string Root = CreateRoot();

    public static string Create(string name) => Directory.CreateDirectory(Path.Combine(Root, name)).FullName;

    private static string CreateRoot()
    {
        string root = Directory.CreateTempSubdirectory("diesis-fixtures-").FullName;
        AppDomain.CurrentDomain.ProcessExit += (_, _) =>
        {
            try
            {
                Directory.Delete(root, recursive: true);
            }
            catch (Exception problem) when (problem is IOException or UnauthorizedAccessException)
            {
                // Windows keeps a file that is still open. It stays among the temporary files.
            }
        };
        return root;
    }
}
