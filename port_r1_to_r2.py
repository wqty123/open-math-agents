#!/usr/bin/env python3
"""Port Erdos19 R1.H1.R1 artifacts mechanically to the two R2.H2 completed-space branches.
Usage from repo root: python3 port_r1_to_r2.py proofs/Erdos19.erdos_19.R1.H1.R1.H1...lean
"""
from pathlib import Path
import re
import sys

SUPPORT_NAMESPACES = [
    'OptMCVC',
    'E19Fournier',
    'E19H4Core',
    'E19Agent9',
    'E19Agent9Tutte',
    'E19Agent9Subcubic',
    'E19NearBlock',
]


def rename_copied_support_namespaces(text: str, tag: str) -> str:
    for ns in SUPPORT_NAMESPACES:
        if f'namespace {ns}' not in text:
            continue
        text = re.sub(r'(?<![A-Za-z0-9_])' + re.escape(ns) + r'\b', ns + tag, text)
    return text

def ports(src: Path):
    name = src.name
    if not name.startswith('Erdos19.erdos_19.R1.H1.R1.'):
        raise ValueError('expected Erdos19.erdos_19.R1.H1.R1.* artifact')
    rest = name[len('Erdos19.erdos_19.R1.H1.R1.'):]
    if rest.startswith('H1'):
        stem = 'H1'
    elif rest.startswith('H3'):
        stem = 'H3'
    else:
        raise ValueError('only H1 small-branch and H3 remaining-critical artifacts are supported')
    suffix = rest[len(stem):]
    text = src.read_text()
    out = []
    for dot, mod in [
        (f'Erdos19.erdos_19.R2.H2.R1.H1.R1.{stem}', 'R_Erdos19_erdos_19_R2_H2_R1_H1_R1'),
        (f'Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.{stem}', 'R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1'),
    ]:
        ported = text.replace('R_Erdos19_erdos_19_R1_H1_R1', mod)
        ported = ported.replace(f'Erdos19.erdos_19.R1.H1.R1.{stem}', dot)
        artifact_name = dot + suffix
        tag = 'D' + str(artifact_name.count('.'))
        ported = rename_copied_support_namespaces(ported, tag)
        dest = src.parent / artifact_name
        dest.write_text(ported)
        out.append(dest)
    return out

if __name__ == '__main__':
    for arg in sys.argv[1:]:
        for p in ports(Path(arg)):
            print(p)
