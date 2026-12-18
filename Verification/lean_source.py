"""Lex comments and strings for source audits, preserving every source position.

This is not a Lean parser. Declaration-shape support remains explicit in the
inventory generator; kernel compilation checks that inventory names exist.
"""
import re

def lex_source(text):
    result=list(text)
    comments=[]
    i=0
    while i<len(text):
        start=i
        if text.startswith('/-',i):
            doc=text.startswith('/--',i)
            depth=1; i+=2
            while i<len(text) and depth:
                if text.startswith('/-',i): depth+=1; i+=2
                elif text.startswith('-/',i): depth-=1; i+=2
                else: i+=1
            if depth: raise ValueError('Unclosed Lean comment')
            comments.append((start,i,'doc' if doc else 'block'))
        elif text.startswith('--',i):
            end=text.find('\n',i); i=len(text) if end<0 else end
            comments.append((start,i,'line'))
        else:
            # A quoted double quote is a Char, not the start of a multiline
            # String. Do not consume primes in identifiers such as map'.
            char=re.match(r"'(?:[^'\\\r\n]|\\(?:u\{[0-9a-fA-F]+\}|u[0-9a-fA-F]{4}|x[0-9a-fA-F]{2}|[^\r\n]))'",text[i:]) if text[i]=="'" and (i==0 or not (text[i-1].isalnum() or text[i-1] in "_'`")) else None
            raw=re.match(r'r(#+)"',text[i:]) if text[i]=='r' and (i==0 or not (text[i-1].isalnum() or text[i-1]=='_')) else None
            if char:
                i+=len(char[0])
            elif raw:
                close='"'+raw[1]
                end=text.find(close,i+len(raw[0]))
                if end<0: raise ValueError('Unclosed Lean raw string')
                i=end+len(close)
            elif text[i]=='"':
                i+=1
                while i<len(text):
                    if text[i]=='\\': i+=2
                    elif text[i]=='"': i+=1; break
                    else: i+=1
            else:
                i+=1; continue
        for j in range(start,min(i,len(result))):
            if result[j]!='\n': result[j]=' '
    return ''.join(result),comments

def mask_comments(text):
    return lex_source(text)[0]

def documented(text,line):
    offset=sum(len(part) for part in text.splitlines(keepends=True)[:line-1])
    before=text[:offset].rstrip()
    before=re.sub(r'(?:@\[[^\]]*\]\s*)+$','',before).rstrip()
    endpoint=len(before)
    _,comments=lex_source(text)
    return any(end==endpoint and kind=='doc' for start,end,kind in comments)
